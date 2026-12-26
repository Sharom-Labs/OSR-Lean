module

public import OSR.FractionalPower.ConstantBases
import OSR.Rewrite

@[expose] public section

/-!
# Exponentials with a constant base: the base may be a negative real

For a base `F` on the cut, `F ^ (b x) = (√F) ^ (2 b x)` and `ln F = 2 ln √F`, and `√F` is off the cut.  So a rule for
`F ^ (b x)` with a negative real `F` is the same rule for `√F` and `2 b`, for which the older statement speaks.

`Expr.weightOfDoubling Fs ds e = some w` says that the value of `e` is multiplied by `2 ^ w` when each `F` of `Fs` becomes `√F` and the
parameters `ds` are doubled.  `holdsWithPrincipalValuesWithHeads_of_doubled_exponents` needs weight `0` for the integrand
and the result, which `decide` proves.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

/-- The integer that the expression is. -/
def _root_.OSR.Expr.integerLiteral? : Expr → Option ℤ
  | .int k => some k
  | _ => none

/-- The expression is one of these variables. -/
def _root_.OSR.Expr.isVariableOf (Fs : List String) : Expr → Bool
  | .var n => Fs.contains n
  | _ => false

theorem exists_of_isVariableOf {Fs : List String} {e : Expr} (h : e.isVariableOf Fs = true) : ∃ F ∈ Fs, e = .var F := by
  cases e <;> simp_all [Expr.isVariableOf]

/-- The power of `2` that the value takes when each `F` of `Fs` becomes `√F` and the parameters `ds` are doubled; `none` if the
value may change otherwise. -/
def _root_.OSR.Expr.weightOfDoubling (Fs ds varying : List String) : Expr → Option ℤ
  | .var n => if n ∈ Fs then none else if n ∈ ds then some 1 else some 0
  | .int _ | .const _ | .nil => some 0
  | .app1 o a =>
    if o = .ln ∧ a.isVariableOf Fs = true then some (-1)
    else if o = .neg then a.weightOfDoubling Fs ds varying
    else if a.weightOfDoubling Fs ds varying = some 0 then some 0 else none
  | .app2 o a b =>
    match a.weightOfDoubling Fs ds varying, b.weightOfDoubling Fs ds varying with
    | some v, some w =>
      match o with
      | .add | .sub => if v = w then some v else none
      | .mul => some (v + w)
      | .div => some (v - w)
      | .root => if v = 0 ∧ w = 0 ∧ (a.variesWith varying || a.isPositiveInteger) = true then some 0 else none
    | _, _ => none
  | .pow a e =>
    if a.isVariableOf Fs = true then if e.weightOfDoubling Fs ds varying = some 1 ∧ e.closed = false then some 0 else none
    else match a.weightOfDoubling Fs ds varying, e.integerLiteral? with
      | some v, some k => some (k * v)
      | some v, none =>
        if v = 0 ∧ e.weightOfDoubling Fs ds varying = some 0 ∧
          (a.variesWith varying || a.isPositiveInteger || e.isIntegerTerm) = true then some 0 else none
      | none, _ => none
  | .cons a r => if a.weightOfDoubling Fs ds varying = some 0 ∧ r.weightOfDoubling Fs ds varying = some 0 then some 0 else none
  | .head _ a | .fn _ a => if a.weightOfDoubling Fs ds varying = some 0 then some 0 else none
  | .bind _ _ b a =>
    if a.weightOfDoubling Fs ds varying = some 0 ∧ ∀ n ∈ b.varList, n ∉ Fs ∧ n ∉ ds then some 0 else none

/-- The same assignment with `√F` for `F` and twice the parameters `ds`. -/
noncomputable def doubledExponents (Fs ds : List String) (σ : String → ℂ) : String → ℂ := fun n =>
  if n ∈ Fs then ComplexFunctions.sqrt (σ n) else if n ∈ ds then 2 * σ n else σ n

theorem log_sqrt {u : ℂ} (h : u ≠ 0) : Complex.log (ComplexFunctions.sqrt u) = Complex.log u / 2 := by
  have h1 := Complex.neg_pi_lt_arg u
  have h2 := Complex.arg_le_pi u
  have him : (Complex.log u * 2⁻¹).im = u.arg * 2⁻¹ := by
    rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.im_mul_ofReal, Complex.log_im]
  rw [ComplexFunctions.sqrt, Complex.cpow_def_of_ne_zero h, Complex.log_exp, div_eq_mul_inv] <;> rw [him] <;> linarith [Real.pi_pos]

theorem sqrt_ne_zero {u : ℂ} (h : u ≠ 0) : ComplexFunctions.sqrt u ≠ 0 := by
  rw [ComplexFunctions.sqrt, Complex.cpow_def_of_ne_zero h]
  exact Complex.exp_ne_zero _

theorem sqrt_mem_slitPlane {u : ℂ} (h : u ≠ 0) : ComplexFunctions.sqrt u ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h' => ?_, sqrt_ne_zero h⟩
  have h1 : (Complex.log (ComplexFunctions.sqrt u)).im = Real.pi := by rw [Complex.log_im, h']
  have h2 : (Complex.log u / 2).im = u.arg / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.log_im]
  rw [log_sqrt h, h2] at h1
  linarith [Complex.arg_le_pi u, Real.pi_pos]

theorem sqrt_pos_of_pos {E : HeadInterpretation ℂ} {u : ℂ}
    (h : (FieldInterpretation.complex.withHeadInterpretation E).lt ((0 : ℤ) : ℂ) u) :
    (FieldInterpretation.complex.withHeadInterpretation E).lt ((0 : ℤ) : ℂ) (ComplexFunctions.sqrt u) := by
  obtain ⟨-, him, hre⟩ := h
  simp only [Int.cast_zero, Complex.zero_re] at hre
  have e : ComplexFunctions.sqrt u = ((u.re ^ (2⁻¹ : ℝ) : ℝ) : ℂ) := by
    rw [ComplexFunctions.sqrt, Complex.ofReal_cpow hre.le, show ((u.re : ℝ) : ℂ) = u from Complex.ext rfl him.symm]
    norm_num
  rw [e]
  exact ⟨by simp, Complex.ofReal_im _, by simpa using Real.rpow_pos_of_pos hre _⟩

theorem sqrt_cpow_two_mul {u : ℂ} (p : ℂ) : ComplexFunctions.sqrt u ^ (2 * p) = u ^ p := by
  by_cases h : u = 0
  · subst h
    by_cases hp : p = 0
    · simp [hp]
    · simp [ComplexFunctions.sqrt, hp]
  · rw [Complex.cpow_def_of_ne_zero (sqrt_ne_zero h), log_sqrt h,
      Complex.cpow_def_of_ne_zero h]
    congr 1; ring

theorem doubledExponents_of_not_mem {Fs ds : List String} {σ : String → ℂ} {n : String} (h : n ∉ Fs ∧ n ∉ ds) :
    doubledExponents Fs ds σ n = σ n := by simp [doubledExponents, h.1, h.2]

section Reading

variable (E : HeadInterpretation ℂ) {Fs ds varying : List String} (hF : ∀ F ∈ Fs, F ∉ varying)

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

include hF in
/-- **The value and the domain with `√F` for `F` and twice the parameters `ds`.** -/
theorem doubledExponents_reading (σ : String → ℂ) (e : Expr) : ∀ w, e.weightOfDoubling Fs ds varying = some w →
    evalWithPowers J Q (doubledExponents Fs ds σ) e = 2 ^ w * evalWithPowers J Q σ e ∧
    (w = 0 → evalArgumentsWithPowers J Q (doubledExponents Fs ds σ) e = evalArgumentsWithPowers J Q σ e) ∧
    (HasValueOffCuts J Q .complex varying σ e ↔ DefinedWithPowers J Q (doubledExponents Fs ds σ) e) ∧
    (ArgumentsHaveValuesOffCuts J Q .complex varying σ e ↔ DefinedArgumentsWithPowers J Q (doubledExponents Fs ds σ) e) := by
  have two : ∀ w : ℤ, (2 : ℂ) ^ w ≠ 0 := fun w => zpow_ne_zero _ two_ne_zero
  have scaled : ∀ {w : ℤ} {z : ℂ}, 2 ^ w * z ≠ 0 ↔ z ≠ 0 := fun {w z} => by simp [two w]
  have L := PrincipalValueLaws.complexWithHeads E
  induction e with
  | var n =>
    intro w h
    simp only [Expr.weightOfDoubling] at h
    refine ⟨?_, fun _ => rfl, Iff.rfl, Iff.rfl⟩
    simp only [evalWithPowers, doubledExponents]
    split at h
    · cases h
    · split at h <;> cases h <;> simp [*]
  | int n => intro w h; cases h; simp [evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers]
  | const c => intro w h; cases c; cases h; simp [evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers]
  | nil => intro w h; cases h; simp [evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers]
  | app1 o a ih =>
    intro w h
    simp only [Expr.weightOfDoubling] at h
    refine ⟨?_, fun _ => rfl, ?_, Iff.rfl⟩ <;> split at h
    · obtain ⟨rfl, ha⟩ := ‹o = .ln ∧ a.isVariableOf Fs = true›
      obtain ⟨F, hm, rfl⟩ := exists_of_isVariableOf ha
      cases h
      simp only [evalWithPowers, doubledExponents, hm, ↓reduceIte]
      change Complex.log (ComplexFunctions.sqrt (σ F)) = 2 ^ (-1 : ℤ) * Complex.log (σ F)
      by_cases h0 : σ F = 0
      · simp [h0, ComplexFunctions.sqrt]
      · rw [log_sqrt h0]; norm_num; ring
    · split at h
      · subst o; simp only [evalWithPowers, (ih w h).1]; ring
      · split at h
        · cases h
          have e1 := (ih 0 ‹_›).1
          rw [zpow_zero, one_mul] at e1 ⊢
          cases o <;> simp only [evalWithPowers, e1]
        · cases h
    · obtain ⟨rfl, ha⟩ := ‹o = .ln ∧ a.isVariableOf Fs = true›
      obtain ⟨F, hm, rfl⟩ := exists_of_isVariableOf ha
      simp only [HasValueOffCuts, DefinedWithPowers, evalWithPowers, doubledExponents, hm, ↓reduceIte, true_and]
      change σ F ≠ 0 ↔ ComplexFunctions.sqrt (σ F) ≠ 0
      refine ⟨sqrt_ne_zero, fun h h' => h (by simp [h', ComplexFunctions.sqrt])⟩
    · split at h
      · subst o; simp only [HasValueOffCuts, DefinedWithPowers, (ih w h).2.2.1]
      · split at h
        · have e1 := (ih 0 ‹_›).1
          rw [zpow_zero, one_mul] at e1
          cases o <;> simp only [HasValueOffCuts, DefinedWithPowers, e1, (ih 0 ‹_›).2.2.1]
        · cases h
  | app2 o a b iha ihb =>
    intro w h
    simp only [Expr.weightOfDoubling] at h
    split at h
    case h_2 => cases h
    rename_i v u hv hu
    obtain ⟨e1, -, d1, -⟩ := iha v hv
    obtain ⟨e2, -, d2, -⟩ := ihb u hu
    refine ⟨?_, fun _ => rfl, ?_, Iff.rfl⟩
    · cases o <;> simp only at h
      · split at h <;> cases h; subst u; simp only [evalWithPowers, e1, e2]; ring
      · split at h <;> cases h; subst u; simp only [evalWithPowers, e1, e2]; ring
      · cases h; simp only [evalWithPowers, e1, e2, zpow_add₀ (two_ne_zero' ℂ)]; ring
      · cases h; simp only [evalWithPowers, e1, e2, zpow_sub₀ (two_ne_zero' ℂ)]; field_simp
      · split at h <;> cases h
        obtain ⟨rfl, rfl, -⟩ := ‹_ ∧ _›
        simp only [zpow_zero, one_mul] at e1 e2 ⊢
        simp only [evalWithPowers, e1, e2]
    · cases o
      case root =>
        simp only at h
        split at h <;> cases h
        obtain ⟨rfl, rfl, hc⟩ := ‹_ ∧ _›
        simp only [zpow_zero, one_mul] at e1 e2
        simp only [HasValueOffCuts, DefinedWithPowers, e1, e2, d1, d2]
        refine and_congr_right fun _ => and_congr_right fun _ => ?_
        cases hva : a.variesWith varying with
        | true => rfl
        | false =>
          simp only [hva, Bool.false_or] at hc
          obtain ⟨k, hk, hk'⟩ := exists_pos_of_isPositiveInteger (I := J) (P := Q) (env := σ) hc
          rw [hk']
          exact ⟨L.root_of_pos k _ hk, L.root _ _⟩
      all_goals simp only [HasValueOffCuts, DefinedWithPowers, e2, d1, d2, scaled]
  | pow a e iha ihe =>
    intro w h
    simp only [Expr.weightOfDoubling] at h
    split at h
    · obtain ⟨F, hm, rfl⟩ := exists_of_isVariableOf ‹_›
      split at h <;> cases h
      obtain ⟨h1, hc⟩ := ‹_ ∧ _›
      obtain ⟨e2, -, d2, -⟩ := ihe 1 h1
      have hv : (Expr.var F).variesWith varying = false := by simp [Expr.variesWith, Expr.varList, hF F hm]
      refine ⟨?_, fun _ => rfl, ?_, Iff.rfl⟩
      · simp only [evalWithPowers, e2, doubledExponents, hm, ↓reduceIte, zpow_one, zpow_zero, one_mul]
        exact sqrt_cpow_two_mul _
      · simp only [HasValueOffCuts, DefinedWithPowers, d2, hv, hc, Bool.false_eq_true, false_and, false_or, evalWithPowers,
          doubledExponents, hm, ↓reduceIte, true_and]
        refine and_congr_right fun _ => ⟨fun h => .inl (sqrt_mem_slitPlane h), fun h h' => ?_⟩
        exact L.pow _ _ h (by simp [h', ComplexFunctions.sqrt])
    · split at h
      · rename_i v k hv hk
        cases h
        obtain ⟨e1, -, d1, -⟩ := iha v hv
        obtain rfl : e = .int k := by cases e <;> simp_all [Expr.integerLiteral?]
        refine ⟨?_, fun _ => rfl, ?_, Iff.rfl⟩
        · simp only [evalWithPowers, e1]
          change (2 ^ v * evalWithPowers J Q σ a) ^ (k : ℂ) = 2 ^ (k * v) * evalWithPowers J Q σ a ^ (k : ℂ)
          rw [Complex.cpow_intCast, Complex.cpow_intCast, mul_zpow, ← zpow_mul, mul_comm v k]
        · simp only [HasValueOffCuts, DefinedWithPowers, d1, evalWithPowers, e1, Expr.closed, true_and]
          have closed : ∀ {u : ℂ}, (u ≠ 0 → ∃ n, (J).toInt? (k : ℂ) = some n ∧ (n < 0 → u ≠ 0)) := fun hu =>
            ⟨k, intValue?_intCast k, fun _ => hu⟩
          refine and_congr_right fun _ => ⟨fun h => .inl ?_, fun h => .inl ?_⟩
          · rcases h with ⟨n, hn, h⟩ | h
            · exact ⟨n, hn, fun hn => scaled.2 (h hn)⟩
            · refine closed (scaled.2 ?_)
              split at h
              · exact L.pow _ _ h
              · exact h
          · rcases h with ⟨n, hn, h⟩ | h
            · exact ⟨n, hn, fun hn => scaled.1 (h hn)⟩
            · exact closed (scaled.1 (L.pow _ _ h))
      · rename_i v hv hk
        split at h <;> cases h
        obtain ⟨rfl, h2, hc⟩ := ‹_ ∧ _›
        obtain ⟨e1, -, d1, -⟩ := iha 0 hv
        obtain ⟨e2, -, d2, -⟩ := ihe 0 h2
        simp only [zpow_zero, one_mul] at e1 e2 ⊢
        refine ⟨by simp only [evalWithPowers, e1, e2], fun _ => rfl, ?_, Iff.rfl⟩
        simp only [HasValueOffCuts, DefinedWithPowers, e1, e2, d1, d2]
        refine and_congr_right fun _ => and_congr_right fun _ => or_congr_right ?_
        cases hva : a.variesWith varying with
        | true => rfl
        | false =>
          simp only [hva, Bool.false_or, Bool.or_eq_true] at hc
          rcases hc with hc | hc
          · obtain ⟨k, hk, hk'⟩ := exists_pos_of_isPositiveInteger (I := J) (P := Q) (env := σ) hc
            rw [hk']
            exact ⟨fun _ => L.pow_of_pos k _ hk, L.pow _ _⟩
          · obtain ⟨k, hk⟩ := exists_evalWithPowers_eq_intCast (I := J) (P := Q) (env := σ) hc
            rw [hk]
            exact ⟨L.pow_int _ k, L.pow _ _⟩
      · cases h
  | cons a r iha ihr =>
    intro w h
    simp only [Expr.weightOfDoubling] at h
    split at h <;> cases h
    obtain ⟨h1, h2⟩ := ‹_ ∧ _›
    obtain ⟨e1, -, d1, -⟩ := iha 0 h1
    obtain ⟨-, e2, -, d2⟩ := ihr 0 h2
    simp only [zpow_zero, one_mul] at e1 ⊢
    simp only [evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers,
      DefinedArgumentsWithPowers, e1, e2 rfl, d1, d2, implies_true, and_self]
  | head h' a ih | fn h' a ih =>
    intro w h
    simp only [Expr.weightOfDoubling] at h
    split at h <;> cases h
    obtain ⟨-, e1, -, d1⟩ := ih 0 ‹_›
    simp only [zpow_zero, one_mul, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers,
      DefinedArgumentsWithPowers, e1 rfl, d1, implies_true, and_self]
  | bind h' x b a _ ih =>
    intro w h
    simp only [Expr.weightOfDoubling] at h
    split at h <;> cases h
    obtain ⟨h1, h2⟩ := ‹_ ∧ _›
    obtain ⟨-, e1, -, d1⟩ := ih 0 h1
    have hb : ∀ n ∈ b.varList, n ≠ x → doubledExponents Fs ds σ n = σ n := fun n hn _ => doubledExponents_of_not_mem (h2 n hn)
    simp only [zpow_zero, one_mul, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers,
      DefinedArgumentsWithPowers, e1 rfl, d1, evalBodies_congr _ x b hb, evalBodiesAsFunctions_congr _ x b hb,
      definedSomewhere_congr _ x b hb, implies_true, and_self]

end Reading

/-- `Expr.weightOfDoubling` for the terms of a condition: the condition stays true. -/
def _root_.OSR.Condition.survivesDoubling (Fs ds : List String) : Condition → Bool
  | .ne a b => decide ((a.isVariableOf Fs = true ∧ (b = .int 1 ∨ b = .int 0)) ∨ (b = .int 0 ∧ (a.weightOfDoubling Fs ds []).isSome = true) ∨
      (a.weightOfDoubling Fs ds [] = some 0 ∧ b.weightOfDoubling Fs ds [] = some 0))
  | .eq a b => decide ((b = .int 0 ∧ (a.weightOfDoubling Fs ds []).isSome = true) ∨
      ((a.weightOfDoubling Fs ds []).isSome = true ∧ a.weightOfDoubling Fs ds [] = b.weightOfDoubling Fs ds []))
  | .gt a b => decide ((a.isVariableOf Fs = true ∧ b = .int 0) ∨ (a.weightOfDoubling Fs ds [] = some 0 ∧ b.weightOfDoubling Fs ds [] = some 0))
  | .ge a b => decide (a.weightOfDoubling Fs ds [] = some 0 ∧ b.weightOfDoubling Fs ds [] = some 0)
  | .defined a => (a.weightOfDoubling Fs ds []).isSome
  | .int a | .nint a | .rat a | .nrat a => decide (a.weightOfDoubling Fs ds [] = some 0)
  | .or c d => c.survivesDoubling Fs ds && d.survivesDoubling Fs ds
  | .pred .. => false

theorem conditionHoldsWithPowers_of_doubledExponents (E : HeadInterpretation ℂ) {Fs ds : List String} {σ : String → ℂ} :
    ∀ c : Condition, c.survivesDoubling Fs ds = true →
      ConditionHoldsWithPrincipalValues _ (PowerExtension.complexWithHeads E) .complex σ c →
        ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads E) (doubledExponents Fs ds σ) c
  | .or c d => fun hc h => by
    simp only [Condition.survivesDoubling, Bool.and_eq_true] at hc
    exact h.imp (conditionHoldsWithPowers_of_doubledExponents E c hc.1) (conditionHoldsWithPowers_of_doubledExponents E d hc.2)
  | .pred .. => fun hc => by cases hc
  | .defined a => fun hc => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hc
    exact (doubledExponents_reading E (by simp) σ a w hw).2.2.1.1
  | .gt a b => fun hc => by
    rcases of_decide_eq_true hc with ⟨ha, rfl⟩ | ⟨h1, h2⟩
    · obtain ⟨F, hm, rfl⟩ := exists_of_isVariableOf ha
      rintro ⟨-, -, h⟩
      refine ⟨trivial, trivial, ?_⟩
      simp only [evalWithPowers, doubledExponents, hm, ↓reduceIte] at h ⊢
      exact sqrt_pos_of_pos h
    · obtain ⟨e1, -, d1, -⟩ := doubledExponents_reading E (by simp) σ a 0 h1
      obtain ⟨e2, -, d2, -⟩ := doubledExponents_reading E (by simp) σ b 0 h2
      rw [zpow_zero, one_mul] at e1 e2
      simp only [ConditionHoldsWithPrincipalValues, ConditionHoldsWithPowers, e1, e2, d1, d2]
      exact id
  | .ge a b => fun hc => by
    obtain ⟨h1, h2⟩ := of_decide_eq_true hc
    obtain ⟨e1, -, d1, -⟩ := doubledExponents_reading E (by simp) σ a 0 h1
    obtain ⟨e2, -, d2, -⟩ := doubledExponents_reading E (by simp) σ b 0 h2
    rw [zpow_zero, one_mul] at e1 e2
    simp only [ConditionHoldsWithPrincipalValues, ConditionHoldsWithPowers, e1, e2, d1, d2]
    exact id
  | .int a | .nint a | .rat a | .nrat a => fun hc => by
    obtain ⟨e1, -, d1, -⟩ := doubledExponents_reading E (by simp) σ a 0 (of_decide_eq_true hc)
    rw [zpow_zero, one_mul] at e1
    simp only [ConditionHoldsWithPrincipalValues, ConditionHoldsWithPowers, e1, d1]
    exact id
  | .eq a b => fun hc h => by
    obtain ⟨h1, h2, h3⟩ := h
    rcases of_decide_eq_true hc with ⟨rfl, hw⟩ | ⟨hw, hw'⟩ <;> obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hw <;>
      obtain ⟨e1, -, d1, -⟩ := doubledExponents_reading E (by simp) σ a w hw
    · refine ⟨d1.1 h1, trivial, ?_⟩
      rw [e1, h3]; simp [evalWithPowers]
    · obtain ⟨e2, -, d2, -⟩ := doubledExponents_reading E (by simp) σ b w (hw' ▸ hw)
      exact ⟨d1.1 h1, d2.1 h2, by rw [e1, e2, h3]⟩
  | .ne a b => fun hc h => by
    obtain ⟨h1, h2, h3⟩ := h
    rcases of_decide_eq_true hc with ⟨ha, rfl | rfl⟩ | ⟨rfl, hw⟩ | ⟨h4, h5⟩
    · obtain ⟨F, hm, rfl⟩ := exists_of_isVariableOf ha
      refine ⟨trivial, trivial, fun h => h3 ?_⟩
      simp only [evalWithPowers, doubledExponents, hm, ↓reduceIte] at h ⊢
      have := congrArg (· ^ 2) h
      simp only [ComplexFunctions.sqrt, Int.cast_one, one_pow] at this ⊢
      rwa [show (2 : ℂ)⁻¹ = (OfNat.ofNat 2 : ℂ)⁻¹ from rfl, Complex.cpow_ofNat_inv_pow] at this
    · obtain ⟨F, hm, rfl⟩ := exists_of_isVariableOf ha
      refine ⟨trivial, trivial, ?_⟩
      simp only [evalWithPowers, doubledExponents, hm, ↓reduceIte, Int.cast_zero, ne_eq] at h3 ⊢
      exact sqrt_ne_zero h3
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hw
      obtain ⟨e1, -, d1, -⟩ := doubledExponents_reading E (by simp) σ a w hw
      refine ⟨d1.1 h1, trivial, ?_⟩
      rw [e1]
      simp only [evalWithPowers, Int.cast_zero] at h3 ⊢
      exact mul_ne_zero (zpow_ne_zero _ two_ne_zero) h3
    · obtain ⟨e1, -, d1, -⟩ := doubledExponents_reading E (by simp) σ a 0 h4
      obtain ⟨e2, -, d2, -⟩ := doubledExponents_reading E (by simp) σ b 0 h5
      rw [zpow_zero, one_mul] at e1 e2
      exact ⟨d1.1 h1, d2.1 h2, by rwa [e1, e2]⟩

section Transfer

variable {Fs ds : List String}

theorem doubledExponents_update {x : String} (h : x ∉ Fs ∧ x ∉ ds) (σ : String → ℂ) (v : ℂ) :
    doubledExponents Fs ds (Function.update σ x v) = Function.update (doubledExponents Fs ds σ) x v := by
  funext n
  by_cases e : n = x
  · subst e; simp [doubledExponents, h.1, h.2]
  · simp [doubledExponents, Function.update_of_ne e]

/-- The statement for the doubled parameters gives the statement for the given ones. -/
theorem holdsOnDomain_of_doubledExponents {r : CalculusRule} {I : FieldInterpretation ℂ} {P : PowerExtension I} {G : Expr}
    {D D' : (String → ℂ) → Expr → Prop} {C C' : (String → ℂ) → Condition → Prop}
    (hv : ∀ n ∈ r.varyingVariables, n ∉ Fs ∧ n ∉ ds) (hh : ∀ i ∈ r.integrals, i.1 ∈ r.varyingVariables) (hlimit : r.shape ≠ .limit)
    (hC : ∀ c ∈ r.conditions, ∀ σ, C' σ c → C (doubledExponents Fs ds σ) c)
    (hG : ∀ σ, (D' σ G ↔ D (doubledExponents Fs ds σ) G) ∧ evalWithPowers I P (doubledExponents Fs ds σ) G = evalWithPowers I P σ G)
    (he : ∀ e ∈ r.claimedExpressions, ∀ σ, (D' σ e ↔ D (doubledExponents Fs ds σ) e) ∧
      evalWithPowers I P (doubledExponents Fs ds σ) e = evalWithPowers I P σ e)
    (h : r.HoldsOnDomain I P D C G) : r.HoldsOnDomain I P D' C' G := by
  have hx := doubledExponents_update (hv r.x List.mem_cons_self)
  have holes : ∀ n ∈ r.integrals.map (·.1), n ∉ Fs ∧ n ∉ ds := fun n hn => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn
    exact hv _ (hh i hi)
  have hΦ : ∀ (σ : String → ℂ) (f : String → ℂ), (fun n => if n ∈ r.integrals.map (·.1) then f n else doubledExponents Fs ds σ n) =
      doubledExponents Fs ds (fun n => if n ∈ r.integrals.map (·.1) then f n else σ n) := fun σ f => by
    funext n
    by_cases hn : n ∈ r.integrals.map (·.1)
    · rw [ite_eq_left hn, doubledExponents_of_not_mem (holes n hn), ite_eq_left hn]
    · simp only [doubledExponents, hn, ite_false]
  have hR := he _ List.mem_cons_self
  have hI : ∀ i ∈ r.integrals, _ := fun i hi => he i.2 (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hi)))
  have hS : ∀ {k g}, r.substs.lookup k = some g → _ := fun {k g} hl =>
    he g (List.mem_cons_of_mem _ (List.mem_append_right _ (mem_of_lookup_eq_some hl)))
  have hsub : ∀ (σ : String → ℂ) k v, substitutedValueAtWithPowers I P (doubledExponents Fs ds σ) r.substs r.x k v =
      substitutedValueAtWithPowers I P σ r.substs r.x k v := fun σ k v => by
    unfold substitutedValueAtWithPowers
    split
    · rw [← hx, (hS ‹_› _).2]
    · rfl
  unfold CalculusRule.HoldsOnDomain at h ⊢
  cases hs : r.shape <;> simp only [hs] at h ⊢
  case limit => exact absurd hs hlimit
  all_goals
    intro env hc t ht
    have h := h (doubledExponents Fs ds env) (fun c hm => hC c hm _ (hc c hm)) t
    simp only [assignmentWithIntegralValues, assignmentWithSubstitutedIntegralValuesWithPowers, hsub, hΦ, ← hx, (hG _).2, (hR _).2,
      ← (hG _).1, ← (hR _).1] at h ⊢
    have h := h ht
  · exact h
  · exact h
  · refine ⟨fun i hi => (h.1 i hi).mono fun _ => (hI i hi _).1.2, fun Φ hΦ => h.2 Φ fun i hi => ?_⟩
    rw [(hI i hi _).2]; exact hΦ i hi
  · refine ⟨fun i hi => ⟨(h.1 i hi).1.mono fun _ h g hg => (hS hg _).1.2 (h g hg), (h.1 i hi).2.mono fun _ => (hI i hi _).1.2⟩,
      fun Φ hΦ => h.2 Φ fun i hi => ?_⟩
    rw [(hI i hi _).2]; exact hΦ i hi
  · intro Φ hΦ
    obtain ⟨h1, h2⟩ := h Φ fun i hi => by rw [(hI i hi _).2]; exact hΦ i hi
    exact ⟨fun i hi => (h1 i hi).mono fun _ => (hI i hi _).1.2, h2⟩

/-- What `holdsWithPrincipalValuesWithHeads_of_doubled_exponents` needs of a rule; `decide` proves it. -/
def _root_.OSR.Calculus.CalculusRule.canDoubleExponents (r : CalculusRule) (Fs ds : List String) : Bool :=
  decide (r.shape ≠ .limit) && r.varyingVariables.all (fun n => decide (n ∉ Fs ∧ n ∉ ds)) &&
  r.integrals.all (fun i => decide (i.1 ∈ r.varyingVariables)) && r.conditions.all (·.survivesDoubling Fs ds) &&
  (r.body :: undefinedOnBranchCutsOf r.body r.offCutComplex ::
    undefinedAtZerosOf (undefinedOnBranchCutsOf r.body r.offCutComplex) r.excluded :: (r.claimedExpressions ++ r.excluded)).all fun e =>
    decide (e.weightOfDoubling Fs ds r.varyingVariables = some 0)

/-- **Exponentials with a constant base.**  If `√F` for `F` and twice the parameters `ds` change neither the integrand
nor the result, then the older statement gives the one with principal values: `F` may be a negative real. -/
theorem holdsWithPrincipalValuesWithHeads_of_doubled_exponents {r : CalculusRule} {hs : List HeadSemantics} (Fs ds : List String)
    (hb : r.canDoubleExponents Fs ds = true) (h : r.HoldsForAllExponentsWithHeads hs .complex) :
    r.HoldsWithPrincipalValuesWithHeads hs .complex := by
  simp only [CalculusRule.canDoubleExponents, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.forall_mem_cons,
    List.forall_mem_append] at hb
  obtain ⟨⟨⟨⟨hlimit, hv⟩, hh⟩, hC⟩, hbody, hcut, hzero, hclaimed, hexcluded⟩ := hb
  refine ⟨h.1, fun E hE => ?_⟩
  have hFv : ∀ F ∈ Fs, F ∉ r.varyingVariables := fun F hF h => (hv F h).1 hF
  have R := fun (e : Expr) (he : e.weightOfDoubling Fs ds r.varyingVariables = some 0) (σ : String → ℂ) => by
    have := doubledExponents_reading E hFv σ e 0 he
    rw [zpow_zero, one_mul] at this
    exact And.intro this.2.2.1 this.1
  have hx := doubledExponents_update (hv r.x List.mem_cons_self)
  have hC' := fun c hc σ => conditionHoldsWithPowers_of_doubledExponents E (σ := σ) c (hC c hc)
  obtain ⟨h1, h2, h3⟩ := holdsOffBranchCutsWithPowers_iff.1 (h.2 E hE)
  refine ⟨fun hne env hc t ht => ?_, fun env hc t ht e he => ?_,
    holdsOnDomain_of_doubledExponents hv hh hlimit hC' (R _ hzero) (fun e he => R e (hclaimed e he)) h3⟩
  · have := h1 hne (doubledExponents Fs ds env) (fun c hm => hC' c hm env (hc c hm)) t
    simp only [← hx, ← (R _ hbody _).1, ← (R _ hcut _).1] at this
    exact this ht
  · have := h2 (doubledExponents Fs ds env) (fun c hm => hC' c hm env (hc c hm)) t
    simp only [← hx, ← (R _ hcut _).1] at this
    have := this ht e he
    simpa only [← (R _ (hexcluded e he) _).1, (R _ (hexcluded e he) _).2] using this

/-- `holdsWithPrincipalValuesWithHeads_of_doubled_exponents` for a statement without heads. -/
theorem holdsWithPrincipalValues_of_doubled_exponents {r : CalculusRule} (Fs ds : List String)
    (hb : r.canDoubleExponents Fs ds = true) (h : r.HoldsForAllExponents .complex) : r.HoldsWithPrincipalValues .complex := by
  simp only [CalculusRule.canDoubleExponents, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.forall_mem_cons,
    List.forall_mem_append] at hb
  obtain ⟨⟨⟨⟨hlimit, hv⟩, hh⟩, hC⟩, hbody, -, -, hclaimed, -⟩ := hb
  have hFv : ∀ F ∈ Fs, F ∉ r.varyingVariables := fun F hF h => (hv F h).1 hF
  have R := fun (e : Expr) (he : e.weightOfDoubling Fs ds r.varyingVariables = some 0) (σ : String → ℂ) => by
    have := doubledExponents_reading FieldInterpretation.complex.ext hFv σ e 0 he
    rw [zpow_zero, one_mul] at this
    exact And.intro this.2.2.1 this.1
  exact holdsOnDomain_of_doubledExponents hv hh hlimit
    (fun c hc σ => conditionHoldsWithPowers_of_doubledExponents FieldInterpretation.complex.ext (σ := σ) c (hC c hc))
    (R _ hbody) (fun e he => R e (hclaimed e he)) (holdsForIntegrandWithPowers_iff.1 h)

end Transfer

end OSR.FractionalPower

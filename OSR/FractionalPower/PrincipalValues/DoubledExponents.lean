module

public import OSR.FractionalPower.PrincipalValues.Laws
import OSR.Rewrite

@[expose] public section

/-!
# Exponentials with the square root of the base and twice the exponent

For a base `F` on the cut, `F ^ (b x) = (√F) ^ (2 b x)` and `ln F = 2 ln √F`, and `√F` is off the cut.
`Expr.weightOfDoubling Fs ds varying e = some w` says that the value of `e` is multiplied by `2 ^ w` when the bases `Fs`
become their square roots and the parameters `ds` are doubled (`value_and_domain_of_doubledExponents`).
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
    else if a.weightOfDoubling Fs ds varying = some 0 ∧ (!o.isUndefinedOnCut || a.variesWith varying) = true then some 0 else none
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
theorem value_and_domain_of_doubledExponents (σ : String → ℂ) (e : Expr) : ∀ w, e.weightOfDoubling Fs ds varying = some w →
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
          have e1 := (ih 0 (And.left ‹_ ∧ _›)).1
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
        · obtain ⟨hw, hc⟩ := ‹_ ∧ _›
          have e1 := (ih 0 hw).1
          rw [zpow_zero, one_mul] at e1
          cases hva : a.variesWith varying
          · have ho : o.isUndefinedOnCut = false := by simpa [hva] using hc
            cases o <;> simp only [HasValueOffCuts, DefinedWithPowers, e1, (ih 0 hw).2.2.1, hva] <;> first
              | exact and_congr_right fun _ => ⟨L.fn_of_not_isUndefinedOnCut _ _ rfl, L.fn _ _⟩
              | cases ho
          · cases o <;> simp only [HasValueOffCuts, DefinedWithPowers, e1, (ih 0 hw).2.2.1, hva]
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

end OSR.FractionalPower

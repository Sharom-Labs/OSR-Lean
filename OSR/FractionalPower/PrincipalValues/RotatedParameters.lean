module

public import OSR.FractionalPower.PrincipalValues.Laws
import OSR.Toolkit.QuadraticBinomialReductionCopies

@[expose] public section

/-!
# Weights: an expression when the parameters are rotated

Multiply every parameter `s` by `exp(-(δ W s) I)`.  If the terms of every sum in `e` have the same weight, `e` is multiplied by
`exp(-(δ W) I)` for its weight `W` (`rotated_value_and_domain`).  A constant base with a positive weight that lies on the cut moves to
the upper side of it, where the principal power is continuous.  So the value for a base on the cut follows from the value for a base off the cut.

A base `F` of exponentials `F ^ u` cannot be rotated, because `u` varies.  Instead `ln F` is multiplied by a positive number below 1, which
takes `F` off the cut, and `u` by its inverse.  So a weight can also have a part `k i`: the factor `exp(δ k)` is positive and moves no
other base over a cut.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-! ## Weights -/

/-- An integer combination of products of exponents, such as `2 - 3 p`. -/
abbrev Weight := List (List String × ℤ)

namespace Weight

/-- The name of `i` in a weight: with the weight `k i` a parameter is multiplied by the positive number `exp(δ k)`. -/
def unit : String := "#i"

/-- The value of a name in a weight. -/
noncomputable def atom (σ : String → ℂ) (s : String) : ℂ := if s = unit then Complex.I else σ s

/-- The value of a weight. -/
noncomputable def val (σ : String → ℂ) : Weight → ℂ
  | [] => 0
  | (m, c) :: w => c * (m.map (atom σ)).prod + val σ w

/-- Add `c m`. -/
def insert (m : List String) (c : ℤ) : Weight → Weight
  | [] => if c = 0 then [] else [(m, c)]
  | (m', c') :: w => if m = m' then (if c + c' = 0 then w else (m, c + c') :: w) else (m', c') :: insert m c w

/-- `u + k v`. -/
def addMul (u : Weight) (k : ℤ) : Weight → Weight
  | [] => u
  | (m, c) :: v => insert m (k * c) (addMul u k v)

/-- The product. -/
def mul (u : Weight) : Weight → Weight
  | [] => []
  | (m, c) :: v => (u.map fun q => (q.1 ++ m, q.2 * c)).foldr (fun q r => insert q.1 q.2 r) (mul u v)

/-- The integer that a weight without exponents is. -/
def integer? : Weight → Option ℤ
  | [] => some 0
  | [([], n)] => some n
  | _ => none

/-- `n w / d`, if every coefficient is an integer. -/
def mulDiv? (n d : ℤ) : Weight → Option Weight
  | [] => some []
  | (m, c) :: w => if n * c % d = 0 then (mulDiv? n d w).map (insert m (n * c / d)) else none

variable (σ : String → ℂ)

theorem val_insert (m : List String) (c : ℤ) (w : Weight) : (insert m c w).val σ = c * (m.map (atom σ)).prod + w.val σ := by
  induction w with
  | nil => unfold insert; split <;> simp_all [val]
  | cons q w ih =>
    unfold insert
    split_ifs with h h0
    · have : (c : ℂ) + q.2 = 0 := by exact_mod_cast h0
      subst h; simp only [val]; linear_combination -(q.1.map (atom σ)).prod * this
    · subst h; simp only [val]; push_cast; ring
    · simp only [val, ih]; ring

theorem val_addMul (u v : Weight) (k : ℤ) : (addMul u k v).val σ = u.val σ + k * v.val σ := by
  induction v with
  | nil => simp [addMul, val]
  | cons q v ih => simp only [addMul, val_insert, ih, val]; push_cast; ring

theorem val_mul (u v : Weight) : (mul u v).val σ = u.val σ * v.val σ := by
  induction v with
  | nil => simp [mul, val]
  | cons q v ih =>
    have h : ∀ (u : Weight) (r : Weight), ((u.map fun p => (p.1 ++ q.1, p.2 * q.2)).foldr (fun p r => insert p.1 p.2 r) r).val σ =
        u.val σ * (q.2 * (q.1.map (atom σ)).prod) + r.val σ := fun u r => by
      induction u with
      | nil => simp [val]
      | cons p u ih => simp only [List.map_cons, List.foldr_cons, val_insert, ih, val, List.map_append, List.prod_append]; push_cast; ring
    simp only [mul, h, ih, val]; ring

theorem val_of_integer? {w : Weight} {n : ℤ} (h : w.integer? = some n) : w.val σ = n := by
  unfold integer? at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp [val]

theorem val_mulDiv? {n d : ℤ} (hd : d ≠ 0) : ∀ {w v : Weight}, mulDiv? n d w = some v → v.val σ = n * (w.val σ / d)
  | [], v, h => by obtain rfl := Option.some.inj h; simp [val]
  | (m, c) :: w, v, h => by
    unfold mulDiv? at h
    split at h
    · rename_i hc
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
      have hd' : (d : ℂ) ≠ 0 := Int.cast_ne_zero.2 hd
      have : ((n * c / d : ℤ) : ℂ) = n * c / d := by
        rw [Int.cast_div (Int.dvd_of_emod_eq_zero hc) hd']; push_cast; rfl
      simp only [val, val_insert, this, val_mulDiv? hd hr]; ring
    · cases h

end Weight

/-- An exponent as a weight and its denominator, in the exponents `ex`. -/
def _root_.OSR.Expr.exponent? (ex : List String) : Expr → Option (Weight × ℤ)
  | .int k => some ([([], k)], 1)
  | .var s => if ex.contains s && s != Weight.unit then some ([([s], 1)], 1) else none
  | .app1 .neg a => a.exponent? ex |>.map fun p => (Weight.addMul [] (-1) p.1, p.2)
  | .app2 .add a b => a.exponent? ex |>.bind fun p => b.exponent? ex |>.map fun q =>
      (Weight.addMul (Weight.addMul [] q.2 p.1) p.2 q.1, p.2 * q.2)
  | .app2 .sub a b => a.exponent? ex |>.bind fun p => b.exponent? ex |>.map fun q =>
      (Weight.addMul (Weight.addMul [] q.2 p.1) (-p.2) q.1, p.2 * q.2)
  | .app2 .mul a b => a.exponent? ex |>.bind fun p => b.exponent? ex |>.map fun q => (p.1.mul q.1, p.2 * q.2)
  | .app2 .div a (.int k) => if k = 0 then none else a.exponent? ex |>.map fun p => (p.1, p.2 * k)
  | .pow (.int k) (.int (-1)) => if k = 0 then none else some ([([], 1)], k)
  | _ => none

/-- `0`, `0 a`, or `0/a`. -/
def _root_.OSR.Expr.isZeroTerm : Expr → Bool
  | .int 0 | .app2 .mul (.int 0) _ | .app2 .div (.int 0) _ => true
  | _ => false

/-- An integer literal, or its negative. -/
def _root_.OSR.Expr.signedIntegerLiteral? : Expr → Option ℤ
  | .int k => some k
  | .app1 .neg (.int k) => some (-k)
  | _ => none

/-- The weight of a parameter. -/
def weightOf (ω : List (String × Weight)) (s : String) : Weight := (ω.lookup s).getD []

/-- `F` is the base of exponentials `F ^ u`, marked with the weight `k e`: its logarithm is multiplied by `exp(-δ k)`, which takes `F` off
the cut, and the exponents have the weight `k i`. -/
def _root_.OSR.Expr.exponentialBase? (ω : List (String × Weight)) : Expr → Option ℤ
  | .var s => match weightOf ω s with
    | [(["#e"], k)] => if 0 < k then some k else none
    | _ => none
  | _ => none

/-- The weight of an expression, if the terms of every sum have the same weight. -/
def _root_.OSR.Expr.weight? (V ex : List String) (ω : List (String × Weight)) : Expr → Option Weight
  | .var s => if ((Expr.var s).exponentialBase? ω).isSome then none else some (weightOf ω s)
  | .int _ | .const _ | .nil => some []
  | .cons a b => if a.weight? V ex ω = some [] ∧ b.weight? V ex ω = some [] then some [] else none
  | .app1 .neg a => a.weight? V ex ω
  | .app1 .ln a => match a.exponentialBase? ω with
    | some k => some [([Weight.unit], -k)]
    | none => if a.weight? V ex ω = some [] then some [] else none
  | .app1 _ a | .head _ a | .fn _ a => if a.weight? V ex ω = some [] then some [] else none
  | .app2 .add a b | .app2 .sub a b => a.weight? V ex ω |>.bind fun u => b.weight? V ex ω |>.bind fun v =>
      if b.isZeroTerm then some u else if a.isZeroTerm then some v else if Weight.addMul u (-1) v = [] then some u else none
  | .app2 .mul a b => a.weight? V ex ω |>.bind fun u => b.weight? V ex ω |>.map fun v => Weight.addMul u 1 v
  | .app2 .div a b => a.weight? V ex ω |>.bind fun u => b.weight? V ex ω |>.map fun v => Weight.addMul u (-1) v
  | .app2 .root a b => if b = .int 2 then a.weight? V ex ω |>.bind fun u => u.integer?.bind fun n => Weight.mulDiv? n 2 [([], 1)] else none
  | .pow a p => match a.exponentialBase? ω with
    | some k => if p.closed = false ∧ p.weight? V ex ω = some [([Weight.unit], k)] then some [] else none
    | none => a.weight? V ex ω |>.bind fun u =>
      match p.signedIntegerLiteral? with
      | some k => some (Weight.addMul [] k u)
      | none => if p.weight? V ex ω = some [] then
          (if u = [] then some [] else u.integer?.bind fun n => p.exponent? ex |>.bind fun q => Weight.mulDiv? n q.2 q.1) else none
  | .bind s x b a => if (Expr.bind s x b a).hasNoConstantBases V && (Expr.bind s x b a).varList.all fun s => weightOf ω s = []
      then some [] else none

theorem exists_of_exponentialBase? {ω : List (String × Weight)} {a : Expr} {k : ℤ} (h : a.exponentialBase? ω = some k) :
    0 < k ∧ ∃ s, a = .var s := by
  unfold Expr.exponentialBase? at h
  split at h
  · split at h
    · split at h
      · rename_i hk
        obtain rfl := Option.some.inj h
        exact ⟨hk, _, rfl⟩
      · cases h
    · cases h
  · cases h

theorem weight?_of_exponentialBase? {V ex : List String} {ω : List (String × Weight)} {a : Expr} {k : ℤ}
    (h : a.exponentialBase? ω = some k) : a.weight? V ex ω = none := by
  obtain ⟨-, s, rfl⟩ := exists_of_exponentialBase? h
  simp [Expr.weight?, h]

/-! ## The rotation -/

/-- `exp(-(δ c) I)`. -/
noncomputable def rotation (δ : ℝ) (c : ℂ) : ℂ := Complex.exp (-(δ * c) * Complex.I)

variable {δ : ℝ}

theorem rotation_ne_zero (δ : ℝ) (c : ℂ) : rotation δ c ≠ 0 := Complex.exp_ne_zero _

theorem rotation_zero (δ : ℝ) : rotation δ 0 = 1 := by simp [rotation]

theorem rotation_add (δ : ℝ) (a b : ℂ) : rotation δ (a + b) = rotation δ a * rotation δ b := by
  rw [rotation, rotation, rotation, ← Complex.exp_add]; congr 1; ring

theorem rotation_neg (δ : ℝ) (a : ℂ) : rotation δ (-a) = (rotation δ a)⁻¹ := by
  rw [rotation, rotation, ← Complex.exp_neg]; congr 1; ring

theorem rotation_int_mul (δ : ℝ) (k : ℤ) (a : ℂ) : rotation δ (k * a) = rotation δ a ^ k := by
  rw [rotation, rotation, ← Complex.exp_int_mul]; congr 1; ring

/-- The rotated base has its argument between the ends of the cut. -/
def RotatesOffCut (δ : ℝ) (n : ℤ) (u : ℂ) : Prop := u = 0 ∨ (-Real.pi < u.arg - δ * n ∧ u.arg - δ * n < Real.pi)

private theorem mul_rotation_eq_exp {u : ℂ} (hu : u ≠ 0) (n : ℤ) :
    u * rotation δ n = Complex.exp (Complex.log u - δ * n * Complex.I) := by
  rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_log hu, rotation]; congr 2; ring

private theorem log_mul_rotation {u : ℂ} {n : ℤ} (hu : u ≠ 0) (h : RotatesOffCut δ n u) :
    Complex.log (u * rotation δ n) = Complex.log u - δ * n * Complex.I ∧ u * rotation δ n ∈ Complex.slitPlane := by
  obtain ⟨h1, h2⟩ := h.resolve_left hu
  have him : (Complex.log u - δ * n * Complex.I).im = u.arg - δ * n := by
    simp [Complex.log_im]
  have hl : Complex.log (u * rotation δ n) = Complex.log u - δ * n * Complex.I := by
    rw [mul_rotation_eq_exp hu, Complex.log_exp (by rw [him]; exact h1) (by rw [him]; exact h2.le)]
  refine ⟨hl, Complex.mem_slitPlane_iff_arg.2 ⟨?_, mul_ne_zero hu (rotation_ne_zero _ _)⟩⟩
  rw [← Complex.log_im, hl, him]; exact h2.ne

theorem mul_rotation_mem_slitPlane {u : ℂ} {n : ℤ} (hu : u ≠ 0) (h : RotatesOffCut δ n u) : u * rotation δ n ∈ Complex.slitPlane :=
  (log_mul_rotation hu h).2

/-- `exp(-δ k)`, for the logarithm of a base of exponentials. -/
theorem rotation_neg_unit (δ : ℝ) (k : ℤ) : rotation δ (-(k * Complex.I)) = (Real.exp (-(δ * k)) : ℝ) := by
  rw [rotation, Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination (δ : ℂ) * k * Complex.I_mul_I

/-- The logarithm of `F ^ exp(-δ k)`, which is off the cut. -/
theorem log_cpow_rotation {k : ℤ} (hδ : 0 < δ) (hk : 0 < k) {u : ℂ} (hu : u ≠ 0) :
    Complex.log (u ^ rotation δ (-(k * Complex.I))) = Complex.log u * rotation δ (-(k * Complex.I)) ∧
      u ^ rotation δ (-(k * Complex.I)) ∈ Complex.slitPlane := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h0 := Real.exp_pos (-(δ * k))
  have h1 : Real.exp (-(δ * k)) < 1 := Real.exp_lt_one_iff.2 (by have := mul_pos hδ hk'; linarith)
  have him : (Complex.log u * rotation δ (-(k * Complex.I))).im = u.arg * Real.exp (-(δ * k)) := by
    rw [rotation_neg_unit, Complex.im_mul_ofReal, Complex.log_im]
  have hlo : -Real.pi < u.arg * Real.exp (-(δ * k)) := by nlinarith [Complex.neg_pi_lt_arg u, Real.pi_pos]
  have hhi : u.arg * Real.exp (-(δ * k)) < Real.pi := by nlinarith [Complex.arg_le_pi u, Real.pi_pos]
  have hl : Complex.log (u ^ rotation δ (-(k * Complex.I))) = Complex.log u * rotation δ (-(k * Complex.I)) := by
    rw [Complex.cpow_def_of_ne_zero hu, Complex.log_exp (by rw [him]; exact hlo) (by rw [him]; exact hhi.le)]
  refine ⟨hl, Complex.mem_slitPlane_iff_arg.2 ⟨?_, ?_⟩⟩
  · rw [← Complex.log_im, hl, him]; exact hhi.ne
  · rw [Complex.cpow_def_of_ne_zero hu]; exact Complex.exp_ne_zero _

theorem cpow_rotation_ne_one {k : ℤ} (hδ : 0 < δ) (hk : 0 < k) {u : ℂ} (h : u ≠ 1) : u ^ rotation δ (-(k * Complex.I)) ≠ 1 := by
  intro h1
  by_cases h0 : u = 0
  · rw [h0, Complex.zero_cpow (rotation_ne_zero _ _)] at h1
    exact zero_ne_one h1
  · have hl := (log_cpow_rotation hδ hk h0).1
    rw [h1, Complex.log_one, eq_comm, mul_eq_zero] at hl
    exact h (by rw [← Complex.exp_log h0, hl.resolve_right (rotation_ne_zero _ _), Complex.exp_zero])

theorem mul_rotation_cpow {u : ℂ} {n : ℤ} (hu : u ≠ 0) (h : RotatesOffCut δ n u) (p : ℂ) :
    (u * rotation δ n) ^ p = u ^ p * rotation δ (n * p) := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hu (rotation_ne_zero _ _)), Complex.cpow_def_of_ne_zero hu, (log_mul_rotation hu h).1,
    rotation, ← Complex.exp_add]
  congr 1; ring

end OSR.FractionalPower

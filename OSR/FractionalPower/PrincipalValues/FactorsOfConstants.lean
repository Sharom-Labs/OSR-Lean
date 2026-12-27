module

public import OSR.FractionalPower.PrincipalValues.CoveredCuts
public import OSR.HeadSemantics

@[expose] public section

/-!
# The sign of a constant from its factors

`Expr.signedFactors` writes a constant as a sign and a list of powers.  `Expr.signFrom?` compares two such lists: `b/a` has the sign of
`-a/b` turned around, because their product is `-1`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus

/-- The factors with `a ^ k` added.  A factor with the exponent 0 stays in the list, because its base may be 0. -/
def insertFactor (a : Expr) (k : ℤ) : List (Expr × ℤ) → List (Expr × ℤ)
  | [] => [(a, k)]
  | q :: l => if q.1 = a then (a, k + q.2) :: l else q :: insertFactor a k l

/-- The factors of `l` times those of `m` to the power `j`. -/
def mulFactors (j : ℤ) (m l : List (Expr × ℤ)) : List (Expr × ℤ) := m.foldr (fun q r => insertFactor q.1 (j * q.2) r) l

/-- The sign (`true` for +) and the factors of a product, without the size of its number. -/
def _root_.OSR.Expr.signedFactors : Expr → Option (Bool × List (Expr × ℤ))
  | .int k => if k = 0 then none else some (decide (0 < k), [])
  | .app1 .neg a => a.signedFactors.map fun m => (!m.1, m.2)
  | .app2 .mul a b => a.signedFactors.bind fun m => b.signedFactors.map fun n => (m.1 == n.1, mulFactors 1 n.2 m.2)
  | .app2 .div a b => a.signedFactors.bind fun m => b.signedFactors.map fun n => (m.1 == n.1, mulFactors (-1) n.2 m.2)
  | .pow a (.int k) => a.signedFactors.map fun m => (m.1 || decide (k % 2 = 0), mulFactors k m.2 [])
  | e => some (true, [(e, 1)])

/-- The sign of `a`, where `b` has the sign `s`: `a` is a positive or negative number times `b` or `1/b`. -/
def _root_.OSR.Expr.signFrom? (a b : Expr) (s : Bool) : Option Bool :=
  match a.signedFactors, b.signedFactors with
  | some m, some n =>
    if n.2.all (fun q => decide (q.2 ≠ 0)) && m.2.all (fun q => decide (q.2 ≠ 0)) &&
        ((mulFactors (-1) n.2 m.2).all (fun q => decide (q.2 = 0)) || (mulFactors 1 n.2 m.2).all fun q => decide (q.2 = 0))
      then some ((m.1 == n.1) == s) else none
  | _, _ => none

section

variable {E : HeadInterpretation ℂ} {ρ : String → ℂ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

variable (E ρ) in
/-- The value of a list of factors. -/
noncomputable def factorsVal (l : List (Expr × ℤ)) : ℂ :=
  (l.map fun q => evalWithPowers J Q ρ q.1 ^ q.2).prod

variable (E ρ) in
/-- The bases of the factors are not 0. -/
def FactorsAreNonzero (l : List (Expr × ℤ)) : Prop := ∀ q ∈ l, evalWithPowers J Q ρ q.1 ≠ 0

theorem factorsVal_insertFactor {a : Expr} (k : ℤ) (ha : evalWithPowers J Q ρ a ≠ 0) :
    ∀ l, factorsVal E ρ (insertFactor a k l) = evalWithPowers J Q ρ a ^ k * factorsVal E ρ l
  | [] => by simp [insertFactor, factorsVal]
  | q :: l => by
    unfold insertFactor
    split
    · rename_i h; subst h
      simp only [factorsVal, List.map_cons, List.prod_cons, zpow_add₀ ha]; ring
    · have := factorsVal_insertFactor k ha l
      simp only [factorsVal, List.map_cons, List.prod_cons] at this ⊢; rw [this]; ring

theorem mem_insertFactor {a : Expr} {k : ℤ} {q : Expr × ℤ} : ∀ {l}, q ∈ insertFactor a k l → q.1 = a ∨ ∃ p ∈ l, p.1 = q.1
  | [], h => .inl (by simp [insertFactor] at h; rw [h])
  | p :: l, h => by
    unfold insertFactor at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inl rfl
      · exact .inr ⟨q, List.mem_cons_of_mem _ h, rfl⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr ⟨q, List.mem_cons_self .., rfl⟩
      · exact (mem_insertFactor h).imp id fun ⟨p, hp, e⟩ => ⟨p, List.mem_cons_of_mem _ hp, e⟩

/-- Every base stays in the list. -/
theorem exists_mem_insertFactor {a : Expr} {k : ℤ} : ∀ l, (∃ q ∈ insertFactor a k l, q.1 = a) ∧ ∀ p ∈ l, ∃ q ∈ insertFactor a k l, q.1 = p.1
  | [] => ⟨⟨_, List.mem_cons_self .., rfl⟩, fun _ h => by cases h⟩
  | p :: l => by
    unfold insertFactor
    split
    · rename_i h
      refine ⟨⟨_, List.mem_cons_self .., rfl⟩, fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨_, List.mem_cons_self .., h.symm⟩
      · exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
    · obtain ⟨⟨q, h1, h2⟩, h3⟩ := exists_mem_insertFactor (a := a) (k := k) l
      refine ⟨⟨q, List.mem_cons_of_mem _ h1, h2⟩, fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨_, List.mem_cons_self .., rfl⟩
      · obtain ⟨r, h, e⟩ := h3 q hq
        exact ⟨r, List.mem_cons_of_mem _ h, e⟩

theorem factorsVal_mulFactors (j : ℤ) {l : List (Expr × ℤ)} : ∀ {m : List (Expr × ℤ)}, FactorsAreNonzero E ρ m →
    factorsVal E ρ (mulFactors j m l) = factorsVal E ρ m ^ j * factorsVal E ρ l
  | [], _ => by simp [mulFactors, factorsVal]
  | q :: m, hm => by
    have ih := factorsVal_mulFactors j (l := l) (m := m) fun q h => hm q (List.mem_cons_of_mem _ h)
    change factorsVal E ρ (insertFactor q.1 (j * q.2) (mulFactors j m l)) = _
    rw [factorsVal_insertFactor _ (hm q (List.mem_cons_self ..)), ih]
    simp only [factorsVal, List.map_cons, List.prod_cons, mul_zpow, ← zpow_mul, mul_comm j]; ring

theorem factorsAreNonzero_mulFactors {j : ℤ} {l : List (Expr × ℤ)} : ∀ {m : List (Expr × ℤ)},
    FactorsAreNonzero E ρ (mulFactors j m l) ↔ FactorsAreNonzero E ρ m ∧ FactorsAreNonzero E ρ l
  | [] => by simp [mulFactors, FactorsAreNonzero]
  | q :: m => by
    have ih := factorsAreNonzero_mulFactors (j := j) (l := l) (m := m)
    have key : FactorsAreNonzero E ρ (insertFactor q.1 (j * q.2) (mulFactors j m l)) ↔
        evalWithPowers J Q ρ q.1 ≠ 0 ∧ FactorsAreNonzero E ρ (mulFactors j m l) := by
      constructor
      · intro h
        obtain ⟨⟨r, h1, h2⟩, h3⟩ := exists_mem_insertFactor (a := q.1) (k := j * q.2) (mulFactors j m l)
        exact ⟨h2 ▸ h r h1, fun p hp => by obtain ⟨r, h4, h5⟩ := h3 p hp; exact h5 ▸ h r h4⟩
      · intro h p hp
        rcases mem_insertFactor hp with e | ⟨r, hr, e⟩
        · exact e ▸ h.1
        · exact e ▸ h.2 r hr
    change FactorsAreNonzero E ρ (insertFactor q.1 (j * q.2) (mulFactors j m l)) ↔ _
    rw [key, ih]
    simp [FactorsAreNonzero, and_assoc]

/-- The number `z` has the sign `s`. -/
def HasSign (s : Bool) (z : ℂ) : Prop := ∃ r : ℝ, 0 < r ∧ z = if s then (r : ℂ) else -r

theorem HasSign.mul {s t : Bool} {z w : ℂ} (hz : HasSign s z) (hw : HasSign t w) : HasSign (s == t) (z * w) := by
  obtain ⟨r, hr, rfl⟩ := hz
  obtain ⟨u, hu, rfl⟩ := hw
  exact ⟨r * u, mul_pos hr hu, by cases s <;> cases t <;> simp⟩

theorem HasSign.inv {s : Bool} {z : ℂ} (hz : HasSign s z) : HasSign s z⁻¹ := by
  obtain ⟨r, hr, rfl⟩ := hz
  refine ⟨r⁻¹, inv_pos.2 hr, ?_⟩
  cases s
  · exact (inv_neg (a := (r : ℂ))).trans (by rw [← Complex.ofReal_inv]; rfl)
  · exact (Complex.ofReal_inv r).symm

theorem HasSign.zpow {s : Bool} {z : ℂ} (hz : HasSign s z) (k : ℤ) : HasSign (s || decide (k % 2 = 0)) (z ^ k) := by
  obtain ⟨r, hr, rfl⟩ := hz
  refine ⟨r ^ k, zpow_pos hr k, ?_⟩
  cases s
  · by_cases hk : k % 2 = 0
    · simp [hk, (Int.even_iff.2 hk).neg_zpow]
    · simp [hk, (Int.not_even_iff_odd.1 (mt Int.even_iff.1 hk)).neg_zpow]
  · simp

theorem HasSign.ne_zero {s : Bool} {z : ℂ} (hz : HasSign s z) : z ≠ 0 := by
  obtain ⟨r, hr, rfl⟩ := hz
  cases s <;> simp [hr.ne']

/-- A product with its sign and its factors, where no factor is 0. -/
theorem exists_eq_mul_factorsVal : ∀ (a : Expr) {m : Bool × List (Expr × ℤ)}, a.signedFactors = some m → FactorsAreNonzero E ρ m.2 →
    ∃ c : ℂ, HasSign m.1 c ∧ evalWithPowers J Q ρ a = c * factorsVal E ρ m.2 := by
  have atom : ∀ {e : Expr} {m : Bool × List (Expr × ℤ)}, some (true, [(e, (1 : ℤ))]) = some m →
      ∃ c : ℂ, HasSign m.1 c ∧ evalWithPowers J Q ρ e = c * factorsVal E ρ m.2 := fun h => by
    obtain rfl := Option.some.inj h
    exact ⟨1, ⟨1, one_pos, by simp⟩, by simp [factorsVal]⟩
  intro a
  induction a with
  | int k =>
    intro m h _
    simp only [Expr.signedFactors] at h
    split at h
    · cases h
    · rename_i hk
      obtain rfl := Option.some.inj h
      refine ⟨k, ?_, by simp [evalWithPowers, factorsVal]⟩
      rcases lt_or_gt_of_ne hk with h | h
      · exact ⟨-k, by exact_mod_cast neg_pos.2 h, by simp [h.not_gt]⟩
      · exact ⟨k, by exact_mod_cast h, by simp [h]⟩
  | app1 o a ih =>
    intro m h hm
    cases o
    case neg =>
      obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨c, ⟨r, hr, rfl⟩, e⟩ := ih hn hm
      refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
      change -evalWithPowers J Q ρ a = _
      rw [e]; cases n.1 <;> simp
    all_goals exact atom h
  | app2 o a b iha ihb =>
    intro m h hm
    cases o
    case mul =>
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h1, h2⟩ := factorsAreNonzero_mulFactors.1 hm
      obtain ⟨c, hc, ec⟩ := iha hu h2
      obtain ⟨d, hd, ed⟩ := ihb hv h1
      refine ⟨c * d, hc.mul hd, ?_⟩
      change evalWithPowers J Q ρ a * evalWithPowers J Q ρ b = _
      rw [ec, ed, factorsVal_mulFactors 1 h1, zpow_one]; ring
    case div =>
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h1, h2⟩ := factorsAreNonzero_mulFactors.1 hm
      obtain ⟨c, hc, ec⟩ := iha hu h2
      obtain ⟨d, hd, ed⟩ := ihb hv h1
      refine ⟨c * d⁻¹, hc.mul hd.inv, ?_⟩
      change evalWithPowers J Q ρ a / evalWithPowers J Q ρ b = _
      rw [ec, ed, factorsVal_mulFactors (-1) h1, zpow_neg, zpow_one, div_eq_mul_inv, mul_inv]; ring
    all_goals exact atom h
  | pow a p iha _ =>
    intro m h hm
    unfold Expr.signedFactors at h
    split at h
    case h_5 he =>
      obtain ⟨rfl, rfl⟩ := Expr.pow.inj he
      rename_i k _
      obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h1, -⟩ := factorsAreNonzero_mulFactors.1 hm
      obtain ⟨c, hc, ec⟩ := iha hn h1
      refine ⟨c ^ k, hc.zpow k, ?_⟩
      change evalWithPowers J Q ρ _ ^ ((k : ℤ) : ℂ) = _
      rw [Complex.cpow_intCast, ec, factorsVal_mulFactors k h1, mul_zpow]; simp [factorsVal]
    case h_6 => exact atom h
    all_goals rename_i he; cases he
  | _ => exact fun h _ => atom h

/-- The bases of a nonzero product are not 0, if no factor has the exponent 0. -/
theorem factorsAreNonzero_of_ne_zero : ∀ (a : Expr) {m : Bool × List (Expr × ℤ)}, a.signedFactors = some m → evalWithPowers J Q ρ a ≠ 0 →
    ∀ q ∈ m.2, q.2 ≠ 0 → evalWithPowers J Q ρ q.1 ≠ 0 := by
  have atom : ∀ {e : Expr} {m : Bool × List (Expr × ℤ)}, some (true, [(e, (1 : ℤ))]) = some m → evalWithPowers J Q ρ e ≠ 0 →
      ∀ q ∈ m.2, q.2 ≠ 0 → evalWithPowers J Q ρ q.1 ≠ 0 := fun h he q hq _ => by
    obtain rfl := Option.some.inj h
    obtain rfl := List.mem_singleton.1 hq
    exact he
  -- a factor of a product comes from one of the lists
  have insert : ∀ {a : Expr} {k : ℤ} {l : List (Expr × ℤ)}, (k ≠ 0 → evalWithPowers J Q ρ a ≠ 0) →
      (∀ q ∈ l, q.2 ≠ 0 → evalWithPowers J Q ρ q.1 ≠ 0) → ∀ q ∈ insertFactor a k l, q.2 ≠ 0 → evalWithPowers J Q ρ q.1 ≠ 0 := by
    intro a k l ha
    induction l with
    | nil => intro _ q hq h0; obtain rfl := List.mem_singleton.1 hq; exact ha h0
    | cons p l ih =>
      intro hl q hq h0
      unfold insertFactor at hq
      split at hq
      · rename_i hp
        rcases List.mem_cons.1 hq with rfl | hq
        · by_cases hk : k = 0
          · subst hk; exact hp ▸ hl p (List.mem_cons_self ..) (by simpa using h0)
          · exact ha hk
        · exact hl q (List.mem_cons_of_mem _ hq) h0
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact hl q (List.mem_cons_self ..) h0
        · exact ih (fun q h => hl q (List.mem_cons_of_mem _ h)) q hq h0
  have mul : ∀ {j : ℤ} {m l : List (Expr × ℤ)}, (∀ q ∈ m, j * q.2 ≠ 0 → evalWithPowers J Q ρ q.1 ≠ 0) →
      (∀ q ∈ l, q.2 ≠ 0 → evalWithPowers J Q ρ q.1 ≠ 0) → ∀ q ∈ mulFactors j m l, q.2 ≠ 0 → evalWithPowers J Q ρ q.1 ≠ 0 := by
    intro j m l hm hl
    induction m with
    | nil => exact hl
    | cons p m ih => exact insert (hm p (List.mem_cons_self ..)) (ih fun q h => hm q (List.mem_cons_of_mem _ h))
  intro a
  induction a with
  | int k =>
    intro m h _ q hq
    simp only [Expr.signedFactors] at h
    split at h
    · cases h
    · obtain rfl := Option.some.inj h; cases hq
  | app1 o a ih =>
    intro m h h0
    cases o
    case neg =>
      obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ih (m := n) hn (neg_ne_zero.1 h0)
    all_goals exact atom h h0
  | app2 o a b iha ihb =>
    intro m h h0
    cases o
    case mul =>
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
      exact mul (fun q hq hj => ihb hv h2 q hq (right_ne_zero_of_mul hj)) (iha hu h1)
    case div =>
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h1, h2⟩ := div_ne_zero_iff.1 h0
      exact mul (fun q hq hj => ihb hv h2 q hq (right_ne_zero_of_mul hj)) (iha hu h1)
    all_goals exact atom h h0
  | pow a p iha _ =>
    intro m h h0
    unfold Expr.signedFactors at h
    split at h
    case h_5 he =>
      obtain ⟨rfl, rfl⟩ := Expr.pow.inj he
      rename_i k _
      obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
      refine mul (fun q hq hj => iha hn (fun h => h0 ?_) q hq (right_ne_zero_of_mul hj)) fun _ h => by cases h
      change evalWithPowers J Q ρ _ ^ ((k : ℤ) : ℂ) = 0
      rw [h, Complex.cpow_intCast, zero_zpow k (left_ne_zero_of_mul hj)]
    case h_6 => exact atom h h0
    all_goals rename_i he; cases he
  | _ => exact fun h h0 => atom h h0

theorem factorsVal_eq_one {l : List (Expr × ℤ)} (h : l.all (fun q => decide (q.2 = 0)) = true) : factorsVal E ρ l = 1 :=
  List.prod_eq_one fun z hz => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
    rw [of_decide_eq_true (List.all_eq_true.1 h q hq), zpow_zero]

theorem hasSign_of_signFrom? {a b : Expr} {s t : Bool} (h : a.signFrom? b s = some t) (hb : HasSign s (evalWithPowers J Q ρ b)) :
    HasSign t (evalWithPowers J Q ρ a) := by
  unfold Expr.signFrom? at h
  split at h
  · rename_i m n hm hn
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      have hn0 : FactorsAreNonzero E ρ n.2 := fun q hq =>
        factorsAreNonzero_of_ne_zero _ hn hb.ne_zero q hq (of_decide_eq_true (List.all_eq_true.1 h1 q hq))
      -- the bases of `a` are bases of `b`
      have hm0 : ∀ j : ℤ, (mulFactors j n.2 m.2).all (fun q => decide (q.2 = 0)) = true → FactorsAreNonzero E ρ m.2 := by
        intro j hj
        suffices H : ∀ (n m : List (Expr × ℤ)), FactorsAreNonzero E ρ n → ∀ q ∈ m, q.2 ≠ 0 →
            evalWithPowers J Q ρ q.1 = 0 → q ∈ mulFactors j n m by
          intro q hq h0
          have hq0 := of_decide_eq_true (List.all_eq_true.1 h2 q hq)
          exact hq0 (of_decide_eq_true (List.all_eq_true.1 hj q (H n.2 m.2 hn0 q hq hq0 h0)))
        intro n m hn q hq hq0 h0
        induction n with
        | nil => exact hq
        | cons p n ih =>
          have ih := ih fun q h => hn q (List.mem_cons_of_mem _ h)
          have hp := hn p (List.mem_cons_self ..)
          change q ∈ insertFactor p.1 (j * p.2) (mulFactors j n m)
          revert ih
          induction mulFactors j n m with
          | nil => exact fun h => by cases h
          | cons r l ihl =>
            intro h
            unfold insertFactor
            split
            · rename_i hr
              rcases List.mem_cons.1 h with rfl | h
              · exact absurd h0 (hr ▸ hp)
              · exact List.mem_cons_of_mem _ h
            · rcases List.mem_cons.1 h with rfl | h
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ihl h)
      obtain ⟨d, hd, ed⟩ := exists_eq_mul_factorsVal _ hn hn0
      have hv0 : factorsVal E ρ n.2 ≠ 0 := fun h => hb.ne_zero (by rw [ed, h, mul_zero])
      -- the common factor has the sign of `b` times that of its number
      have hv : HasSign (s == n.1) (factorsVal E ρ n.2) := by
        have := hb.mul hd.inv
        rwa [ed, mul_comm d, mul_inv_cancel_right₀ hd.ne_zero] at this
      have fin : ∀ j : ℤ, j = 1 ∨ j = -1 → (mulFactors j n.2 m.2).all (fun q => decide (q.2 = 0)) = true →
          HasSign ((m.1 == n.1) == s) (evalWithPowers J Q ρ a) := fun j hj h3 => by
        obtain ⟨c, hc, ec⟩ := exists_eq_mul_factorsVal _ hm (hm0 j h3)
        have h4 := factorsVal_mulFactors (E := E) (ρ := ρ) j (l := m.2) hn0
        rw [factorsVal_eq_one h3] at h4
        have h5 : HasSign (s == n.1) (factorsVal E ρ m.2) := by
          rcases hj with rfl | rfl
          · have : factorsVal E ρ m.2 = (factorsVal E ρ n.2)⁻¹ := by rw [zpow_one] at h4; exact eq_inv_of_mul_eq_one_right h4.symm
            rw [this]; exact hv.inv
          · have : factorsVal E ρ m.2 = factorsVal E ρ n.2 := by
              rw [zpow_neg, zpow_one] at h4
              field_simp at h4; exact h4.symm
            rw [this]; exact hv
        have h6 := hc.mul h5
        rw [← ec] at h6
        convert h6 using 1
        cases m.1 <;> cases n.1 <;> cases s <;> rfl
      rcases h3 with h3 | h3
      · exact fin (-1) (.inr rfl) h3
      · exact fin 1 (.inl rfl) h3
    · cases h
  · cases h

end

end OSR.FractionalPower

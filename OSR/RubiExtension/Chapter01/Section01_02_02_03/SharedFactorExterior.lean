module

public import OSR.RubiExtension.Chapter01.Section01_02_02_03.SharedFactor
import OSR.Toolkit.RealPowers
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

namespace OSR.RubiExtension.Trinomials.SharedFactor.Exterior

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def intercept : Expr := add (mul b e) (neg (mul c d))
def slope : Expr := mul c e
def scale : Expr := .pow (mul (.int 1) (.pow (.pow e (.int 2)) (.int (-1)))) p
def order : Expr := add (mul (.int (-4)) p) (.int (-4))
def halfOrder : Expr := add p (mul (.int 1) (.pow (.int 2) (.int (-1))))
def residual : Expr := mul (.pow x order)
  (target (add (neg e) (mul (neg d) xSquared)) (add (neg slope) (mul (neg intercept) xSquared)))

/-- Reciprocal substitution makes both formerly exterior powers accessible
with nonnegative intercepts, and the two orientation reversals cancel. -/
def rule : CalculusRule :=
  { written "Exterior" binomial otherFactor [] [] with
    shape := .antiderivSubst

    result := mul scale (.var "I1")
    conditions := [.ne e (.int 0), .eq remainder (.int 0), .ge d (.int 0),
      .ge (.int 0) intercept, .ge (.int 0) slope, .int halfOrder]
    integrals := [("I1", residual)]
    substs := [("I1", mul (.int 1) (.pow x (.int (-1))))] }

def positiveResidual : Expr := mul (.pow x order)
  (target (add e (mul d xSquared)) (add slope (mul intercept xSquared)))

/-- When the shared factor is positive and the complement starts
nonpositive, inversion moves the exterior chart to positive intercepts. -/
def positiveRule : CalculusRule :=
  { rule with
    id := "integration.rubiExtension01_02_02_03SharedFactorPositiveExterior"
    result := mul (neg scale) (.var "I1")
    conditions := [.ne e (.int 0), .eq remainder (.int 0), .ge d (.int 0),
      .ge e (.int 0), .ge (.int 0) intercept, .int halfOrder]
    integrals := [("I1", positiveResidual)] }

private theorem reciprocal_kernel (E : HeadInterpretation ℝ) {S A W v q : ℝ} {n : ℤ}
    (hv : v ≠ 0) (hS : 0 < S) (ha : 0 < A) (hw : 0 < W) (hnq : (n : ℝ) = -2 * q - 2) :
    let Z := v ^ 2
    (Z * A) * (S * ((Z * A) * (Z * W))) ^ q = S ^ q *
      ((PowerExtension.realWithHeads E).pow v⁻¹ ((2 * n : ℤ) : ℝ) * (A ^ (q + 1) * W ^ q) * Z⁻¹) := by
  intro Z
  let L := InterpretationLaws.realWithHeads E
  have hZ : 0 < Z := sq_pos_of_ne_zero hv
  have hM : (PowerExtension.realWithHeads E).pow v⁻¹ ((2 * n : ℤ) : ℝ) = Z ^ (2 * q + 2) := by
    rw [L.pow.pow_int, zpow_mul, zpow_ofNat, inv_pow]
    change Z⁻¹ ^ n = _
    rw [inv_zpow, ← Real.rpow_intCast, ← Real.rpow_neg hZ.le, hnq]
    congr 1
    ring
  rw [hM, Real.mul_rpow hS.le (by positivity), Real.mul_rpow (by positivity : 0 ≤ Z * A)
    (by positivity : 0 ≤ Z * W), Real.mul_rpow hZ.le ha.le, Real.mul_rpow hZ.le hw.le,
    Real.rpow_add ha, show 2 * q + 2 = q + q + 2 by ring, Real.rpow_add hZ,
    Real.rpow_add hZ, Real.rpow_two, Real.rpow_one]
  field_simp [hZ.ne']

theorem rule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] rule .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  let P := PowerExtension.realWithHeads E
  refine L.substitution_reciprocal fun env hc => ?_
  simp only [rule, written, source, scale, residual, order, halfOrder, intercept, slope, target,
    a, b, c, d, e, p, x, xSquared, binomial, quartic, remainder, add, mul, neg] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, hrem, hd, hv₀, hv₂, ⟨j, hj⟩⟩ := hc
  rw [one_mul] at hj
  let S := (env "e" ^ 2)⁻¹
  have hS : 0 < S := inv_pos.mpr (sq_pos_of_ne_zero he)
  let q := env "p"
  refine ⟨-(S ^ q), fun v hv => ?_⟩
  let Q := env "a" + env "b" * v ^ 2 + env "c" * v ^ 4
  let C := env "b" * env "e" + -1 * (env "c" * env "d")
  let B := env "c" * env "e"
  let U := env "d" + env "e" * v ^ 2
  let V := C + B * v ^ 2
  have eqQ : Q = S * (U * V) := split_eq he hrem v
  have hp : P.powDefined Q q := hv
  have hQ : 0 < Q := by
    have hr := L.root_of_half Q q j hp hj
    exact lt_of_le_of_ne hr.2 (L.pow.ne_zero _ _ hp).symm
  have hV₀ : V ≤ 0 := add_nonpos (hv₀.elim le_of_lt (fun h => le_of_eq h.symm))
    (mul_nonpos_of_nonpos_of_nonneg (hv₂.elim le_of_lt (fun h => le_of_eq h.symm)) (sq_nonneg v))
  have hUV : 0 < U * V := (pos_of_mul_pos_right (eqQ ▸ hQ) hS.le)
  have hU : U < 0 := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h hV₀)) hUV
  have hV : V < 0 := lt_of_le_of_ne hV₀ (fun hz => hUV.ne' ((congrArg (U * ·) hz).trans (mul_zero U)))
  have hn : v ≠ 0 := by
    rintro rfl
    have h := hd.elim le_of_lt (fun hh => le_of_eq hh.symm)
    exact (not_lt_of_ge h) (by simpa [U] using hU)
  let Z := v ^ 2
  have hZ : 0 < Z := sq_pos_of_ne_zero hn
  let A := -env "e" + -env "d" * v⁻¹ ^ 2
  let W := -B + -C * v⁻¹ ^ 2
  have hA : A = -U / Z := by dsimp [A, U, Z]; rw [inv_pow]; field_simp [hn]; ring
  have hW : W = -V / Z := by dsimp [W, V, Z]; rw [inv_pow]; field_simp [hn]; ring
  have ha : 0 < A := by rw [hA]; exact div_pos (neg_pos.2 hU) hZ
  have hw : 0 < W := by rw [hW]; exact div_pos (neg_pos.2 hV) hZ
  let n : ℤ := -(2 * j) - 1
  have heven : -4 * q + -4 = ((2 * n : ℤ) : ℝ) := by
    dsimp [q, n]; push_cast; linarith [hj]
  have hnq : (n : ℝ) = -2 * q - 2 := by dsimp [q, n]; push_cast; linarith [hj]
  have hM : P.powDefined v⁻¹ (-4 * q + -4) := by
    rw [heven]; exact L.pow.int_defined _ _ (inv_ne_zero hn)
  refine ⟨hn, ?_, ?_, ?_⟩
  · simp only [Bool.and_false, Bool.false_eq_true, false_and, false_or]

    change P.powDefined v⁻¹ (-4 * q + -4) ∧ P.powDefined (-1 * env "e" + -1 * env "d" * v⁻¹ ^ 2) (q + 1) ∧
      P.powDefined (-1 * B + -1 * C * v⁻¹ ^ 2) q
    simpa only [neg_one_mul] using And.intro hM (And.intro (show P.powDefined A (q + 1) from .inl ha)
      (show P.powDefined W q from .inl hw))
  · change U * P.pow Q q = -(S ^ q) *
      ((P.pow v⁻¹ (-4 * q + -4) * (P.pow (-1 * env "e" + -1 * env "d" * v⁻¹ ^ 2) (q + 1) *
        P.pow (-1 * B + -1 * C * v⁻¹ ^ 2) q)) * Z⁻¹)
    simp only [neg_one_mul]
    change U * Q ^ q = -(S ^ q) * ((P.pow v⁻¹ (-4 * q + -4) * (A ^ (q + 1) * W ^ q)) * Z⁻¹)
    have hu' : U = -(Z * A) := by rw [hA]; field_simp [hZ.ne']
    have hv' : V = -(Z * W) := by rw [hW]; field_simp [hZ.ne']
    rw [heven, eqQ, hu', hv', neg_mul_neg, neg_mul, neg_mul (S ^ q)]
    exact congrArg Neg.neg (reciprocal_kernel E hn hS ha hw hnq)
  · intro z
    have hpS : P.powDefined S q := .inl hS
    simp only [L.pow.pow_neg_one, one_mul, P, realWithHeads_pow, neg_neg]
    exact ⟨⟨pow_ne_zero _ he, hpS⟩, rfl⟩

theorem positiveRule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] positiveRule .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  let P := PowerExtension.realWithHeads E
  refine L.substitution_reciprocal fun env hc => ?_
  simp only [positiveRule, rule, written, source, scale, positiveResidual, order, halfOrder, intercept, slope, target,
    a, b, c, d, e, p, x, xSquared, binomial, quartic, remainder, add, mul, neg] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, hrem, hd, hslope, hv₀, ⟨j, hj⟩⟩ := hc
  rw [one_mul] at hj
  let S := (env "e" ^ 2)⁻¹
  have hS : 0 < S := inv_pos.mpr (sq_pos_of_ne_zero he)
  let q := env "p"
  refine ⟨S ^ q, fun v hv => ?_⟩
  let Q := env "a" + env "b" * v ^ 2 + env "c" * v ^ 4
  let C := env "b" * env "e" + -1 * (env "c" * env "d")
  let B := env "c" * env "e"
  let U := env "d" + env "e" * v ^ 2
  let V := C + B * v ^ 2
  have eqQ : Q = S * (U * V) := split_eq he hrem v
  have hp : P.powDefined Q q := hv
  have hQ : 0 < Q := by
    have hr := L.root_of_half Q q j hp hj
    exact lt_of_le_of_ne hr.2 (L.pow.ne_zero _ _ hp).symm
  have hd₀ : 0 ≤ env "d" := hd.elim le_of_lt (fun h => le_of_eq h.symm)
  have he₀ : 0 ≤ env "e" := hslope.elim le_of_lt (fun h => le_of_eq h.symm)
  have hc₀ : C ≤ 0 := hv₀.elim le_of_lt (fun h => le_of_eq h.symm)
  have hUV : 0 < U * V := pos_of_mul_pos_right (eqQ ▸ hQ) hS.le
  have hU₀ : 0 ≤ U := add_nonneg hd₀ (mul_nonneg he₀ (sq_nonneg v))
  have hV : 0 < V := pos_of_mul_pos_right hUV hU₀
  have hU : 0 < U := pos_of_mul_pos_left hUV hV.le
  have hn : v ≠ 0 := by
    rintro rfl
    exact (not_lt_of_ge hc₀) (by simpa [V] using hV)
  let Z := v ^ 2
  have hZ : 0 < Z := sq_pos_of_ne_zero hn
  let A := env "e" + env "d" * v⁻¹ ^ 2
  let W := B + C * v⁻¹ ^ 2
  have hA : A = U / Z := by dsimp [A, U, Z]; rw [inv_pow]; field_simp [hn]; ring
  have hW : W = V / Z := by dsimp [W, V, Z]; rw [inv_pow]; field_simp [hn]; ring
  have ha : 0 < A := by rw [hA]; exact div_pos hU hZ
  have hw : 0 < W := by rw [hW]; exact div_pos hV hZ
  let n : ℤ := -(2 * j) - 1
  have heven : -4 * q + -4 = ((2 * n : ℤ) : ℝ) := by
    dsimp [q, n]; push_cast; linarith [hj]
  have hnq : (n : ℝ) = -2 * q - 2 := by dsimp [q, n]; push_cast; linarith [hj]
  have hM : P.powDefined v⁻¹ (-4 * q + -4) := by
    rw [heven]; exact L.pow.int_defined _ _ (inv_ne_zero hn)
  refine ⟨hn, ?_, ?_, ?_⟩
  · simp only [Bool.and_false, Bool.false_eq_true, false_and, false_or]

    change P.powDefined v⁻¹ (-4 * q + -4) ∧ P.powDefined (env "e" + env "d" * v⁻¹ ^ 2) (q + 1) ∧
      P.powDefined (B + C * v⁻¹ ^ 2) q
    exact And.intro hM (And.intro (show P.powDefined A (q + 1) from .inl ha)
      (show P.powDefined W q from .inl hw))
  · change U * Q ^ q = S ^ q *
      ((P.pow v⁻¹ (-4 * q + -4) * (A ^ (q + 1) * W ^ q)) * Z⁻¹)
    have hu' : U = Z * A := by rw [hA]; field_simp [hZ.ne']
    have hv' : V = Z * W := by rw [hW]; field_simp [hZ.ne']
    rw [heven, eqQ, hu', hv']
    exact reciprocal_kernel E hn hS ha hw hnq
  · intro z
    have hpS : P.powDefined S q := .inl hS
    simp only [L.pow.pow_neg_one, one_mul, P, realWithHeads_pow, neg_one_mul]
    exact ⟨⟨pow_ne_zero _ he, hpS⟩, rfl⟩

end OSR.RubiExtension.Trinomials.SharedFactor.Exterior

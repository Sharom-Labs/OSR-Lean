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

def signedCoefficient (negative : Bool) (u : Expr) : Expr := if negative then neg u else u

/-- Literal `a+c*x^4` on the exterior locus, with either sign of the
binomial slope. The quartic positivity itself excludes the origin. -/
def literalRule (negative : Bool) : CalculusRule :=
  { rule with
    id := "integration.rubiExtension01_02_02_03SharedFactorLiteral" ++
      (if negative then "Exterior" else "PositiveExterior")
    body := evenSource
    independent := ["a", "c", "d", "e", "p"]
    result := mul (if negative then scale else neg scale) (.var "I1")
    conditions := [.gt c (.int 0), if negative then .gt (.int 0) e else .gt e (.int 0),
      .eq evenRemainder (.int 0), .int halfOrder]
    integrals := [("I1", mul (.pow x order)
      (target (add (signedCoefficient negative e) (mul (signedCoefficient negative d) xSquared))
        (add (signedCoefficient negative slope) (mul (signedCoefficient negative evenIntercept) xSquared))))] }

def literalExteriorRule : CalculusRule := literalRule true
def literalPositiveExteriorRule : CalculusRule := literalRule false

private theorem literal_data (E : HeadInterpretation ℝ) {a c d e v q : ℝ} {j : ℤ}
    (hc : 0 < c) (he : e ≠ 0) (hrem : a * e ^ 2 + c * d * d = 0)
    (hj : q + 1 / 2 = (j : ℝ)) (hp : (PowerExtension.realWithHeads E).powDefined (a + c * v ^ 4) q) :
    v ≠ 0 ∧ |d| < |e| * v ^ 2 ∧
      a + c * v ^ 4 = (e ^ 2)⁻¹ * ((d + e * v ^ 2) * (- (c * d) + c * e * v ^ 2)) := by
  have hj' : q + (2 : ℝ)⁻¹ = j := by simpa [div_eq_mul_inv] using hj
  let L := InterpretationLaws.realWithHeads E
  have hQ : 0 < a + c * v ^ 4 :=
    lt_of_le_of_ne (L.root_of_half _ _ j hp hj').2 (L.pow.ne_zero _ _ hp).symm
  have h := mul_pos hQ (sq_pos_of_ne_zero he)
  have hprod : (a + c * v ^ 4) * e ^ 2 = c * ((|e| * v ^ 2) ^ 2 - |d| ^ 2) := by
    rw [mul_pow, sq_abs, sq_abs]
    linear_combination hrem
  rw [hprod] at h
  have hlt : |d| < |e| * v ^ 2 := by
    have hsq := sub_pos.mp (pos_of_mul_pos_right h hc.le)
    by_contra! hle
    have hn := mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ |d| + |e| * v ^ 2 by positivity)
    nlinarith only [hn, hsq]
  refine ⟨fun hv => ?_, hlt, ?_⟩
  · simp only [hv, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hlt
    exact (not_lt_of_ge (abs_nonneg d)) hlt
  · have hs := split_eq (b := 0) he (by simpa using hrem) v
    simpa only [zero_mul, mul_zero, neg_one_mul, neg_zero, add_zero, zero_add] using hs

private theorem literal_pullback (E : HeadInterpretation ℝ) {a c d e v q σ : ℝ} {j : ℤ}
    (hc : 0 < c) (he : e ≠ 0) (hrem : a * e ^ 2 + c * d * d = 0)
    (hj : q + 1 / 2 = (j : ℝ)) (hp : (PowerExtension.realWithHeads E).powDefined (a + c * v ^ 4) q)
    (hσ : σ = 1 ∨ σ = -1) (hs : σ * e = |e|) :
    let P := PowerExtension.realWithHeads E
    let A := σ * (e + d * v⁻¹ ^ 2)
    let W := σ * (c * e - c * d * v⁻¹ ^ 2)
    v ≠ 0 ∧ P.powDefined v⁻¹ (-4 * q + -4) ∧ 0 < A ∧ 0 < W ∧
    (d + e * v ^ 2) * (a + c * v ^ 4) ^ q = σ * ((e ^ 2)⁻¹ ^ q) *
      ((P.pow v⁻¹ (-4 * q + -4) * (A ^ (q + 1) * W ^ q)) * (v ^ 2)⁻¹) := by
  intro P A W
  obtain ⟨hn, hlt, hQ⟩ := literal_data E hc he hrem hj hp
  let Z := v ^ 2
  let U := d + e * Z
  let V := -(c * d) + c * e * Z
  have hZ : 0 < Z := sq_pos_of_ne_zero hn
  have hσ₂ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ha₀ : 0 < σ * U := by
    dsimp only [U, Z]
    rw [mul_add, ← mul_assoc, hs]
    rcases hσ with rfl | rfl
    · rw [one_mul]; linarith [neg_abs_le d]
    · rw [neg_one_mul]; linarith [le_abs_self d]
  have hw₀ : 0 < σ * V := by
    have haux : 0 < -(σ * d) + |e| * v ^ 2 := by
      rcases hσ with rfl | rfl
      · rw [one_mul]; linarith [le_abs_self d]
      · rw [neg_one_mul, neg_neg]; linarith [neg_abs_le d]
    calc
      0 < c * (-(σ * d) + |e| * v ^ 2) := mul_pos hc haux
      _ = σ * V := by rw [← hs]; unfold V Z; ring
  have hA : Z * A = σ * U := by
    dsimp [A, U, Z]; rw [inv_pow]; field_simp [hn]; ring
  have hW : Z * W = σ * V := by
    dsimp [W, V, Z]; rw [inv_pow]; field_simp [hn]; ring
  have ha := pos_of_mul_pos_right (hA ▸ ha₀) hZ.le
  have hw := pos_of_mul_pos_right (hW ▸ hw₀) hZ.le
  let n : ℤ := -(2 * j) - 1
  have heven : -4 * q + -4 = ((2 * n : ℤ) : ℝ) := by dsimp [n]; push_cast; linarith
  have hnq : (n : ℝ) = -2 * q - 2 := by dsimp [n]; push_cast; linarith
  have hM : P.powDefined v⁻¹ (-4 * q + -4) := by
    rw [heven]; exact (InterpretationLaws.realWithHeads E).pow.int_defined _ _ (inv_ne_zero hn)
  refine ⟨hn, hM, ha, hw, ?_⟩
  have hu : U = σ * (Z * A) := by rw [hA, ← mul_assoc, hσ₂, one_mul]
  have huv : U * V = (Z * A) * (Z * W) := by rw [hA, hW, mul_mul_mul_comm, hσ₂, one_mul]
  change U * (a + c * v ^ 4) ^ q = _
  change a + c * v ^ 4 = (e ^ 2)⁻¹ * (U * V) at hQ
  rw [hQ, huv, hu, heven]
  simpa only [mul_assoc] using
    congrArg (σ * ·) (reciprocal_kernel E hn (inv_pos.mpr (sq_pos_of_ne_zero he)) ha hw hnq)

theorem literal_positive_exterior_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads [] literalPositiveExteriorRule .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  let P := PowerExtension.realWithHeads E
  refine L.substitution_reciprocal fun env hc => ?_
  simp only [literalPositiveExteriorRule, literalRule, rule, written, evenSource, evenQuartic,
    evenIntercept, evenRemainder, signedCoefficient, scale, order, halfOrder, slope, target, a, c, d, e, p, x,
    xSquared, binomial, add, mul, neg, Bool.false_eq_true, ite_false, id_eq] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hc, he, hrem, j, hj⟩ := hc
  let S := (env "e" ^ 2)⁻¹
  let q := env "p"
  have he' : env "e" ≠ 0 := (show 0 < env "e" from he).ne'
  have hs : (1 : ℝ) * env "e" = |env "e"| := by rw [one_mul, abs_of_pos he]
  have hj' : q + 1 / 2 = j := by simpa [q, div_eq_mul_inv] using hj
  refine ⟨S ^ q, fun v hv => ?_⟩
  obtain ⟨hn, hM, ha, hw, hEq⟩ := literal_pullback E hc he' hrem hj' hv (.inl rfl) hs
  simp only [one_mul, neg_one_mul] at ha hw hEq
  have hdA : P.powDefined (env "e" + env "d" * v⁻¹ ^ 2) (q + 1) := .inl ha
  have hdW : P.powDefined (env "c" * env "e" - env "c" * env "d" * v⁻¹ ^ 2) q := .inl hw
  refine ⟨hn, ?_, ?_, ?_⟩
  · simpa only [Bool.and_false, Bool.false_eq_true, false_and, false_or, one_mul, neg_mul, neg_one_mul,
      ← sub_eq_add_neg] using And.intro hM (And.intro hdA hdW)
  · simpa only [realWithHeads_pow, one_mul, neg_mul, neg_one_mul, ← sub_eq_add_neg] using hEq
  · intro z
    have hpS : P.powDefined S q := .inl (inv_pos.mpr (sq_pos_of_ne_zero he'))
    simp only [L.pow.pow_neg_one, one_mul, P, realWithHeads_pow, neg_one_mul]
    exact ⟨⟨pow_ne_zero _ he', hpS⟩, rfl⟩

theorem literal_exterior_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads [] literalExteriorRule .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  let P := PowerExtension.realWithHeads E
  refine L.substitution_reciprocal fun env hc => ?_
  simp only [literalExteriorRule, literalRule, rule, written, evenSource, evenQuartic,
    evenIntercept, evenRemainder, signedCoefficient, scale, order, halfOrder, slope, target, a, c, d, e, p, x,
    xSquared, binomial, add, mul, neg, ite_true] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hc, he, hrem, j, hj⟩ := hc
  let S := (env "e" ^ 2)⁻¹
  let q := env "p"
  have he' : env "e" ≠ 0 := (show env "e" < 0 from he).ne
  have hs : (-1 : ℝ) * env "e" = |env "e"| := by rw [neg_one_mul, abs_of_neg he]
  have hj' : q + 1 / 2 = j := by simpa [q, div_eq_mul_inv] using hj
  refine ⟨-(S ^ q), fun v hv => ?_⟩
  obtain ⟨hn, hM, ha, hw, hEq⟩ := literal_pullback E hc he' hrem hj' hv (.inr rfl) hs
  have hdA : P.powDefined (-(env "e" + env "d" * v⁻¹ ^ 2)) (q + 1) := .inl (by simpa using ha)
  have hdW : P.powDefined (-(env "c" * env "e" - env "c" * env "d" * v⁻¹ ^ 2)) q := .inl (by simpa using hw)
  refine ⟨hn, ?_, ?_, ?_⟩
  · simpa only [Bool.and_false, Bool.false_eq_true, false_and, false_or, one_mul, neg_one_mul, neg_neg,
      neg_add_rev, add_comm, neg_sub, sub_eq_add_neg, neg_mul] using
      And.intro hM (And.intro hdA hdW)
  · simpa only [realWithHeads_pow, one_mul, neg_one_mul, neg_neg, neg_add_rev, add_comm, neg_sub, sub_eq_add_neg,
      neg_mul] using hEq
  · intro z
    have hpS : P.powDefined S q := .inl (inv_pos.mpr (sq_pos_of_ne_zero he'))
    simp only [L.pow.pow_neg_one, one_mul, P, realWithHeads_pow, neg_neg]
    exact ⟨⟨pow_ne_zero _ he', hpS⟩, rfl⟩

end OSR.RubiExtension.Trinomials.SharedFactor.Exterior

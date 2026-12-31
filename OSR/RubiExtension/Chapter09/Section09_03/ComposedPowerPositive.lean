module

public import OSR.RubiExtension.Chapter09.Section09_03.ComposedPowerSubstitution
public import OSR.Toolkit.FactorSlope
public import OSR.Toolkit.Hypergeometric2F1
import OSR.Toolkit.Hypergeometric2F1Calc

@[expose] public section

/-! Positive lattice orders: a finite expansion in the linear inner base. -/

namespace OSR.RubiExtension.ComposedPowers

open OSR OSR.FractionalPower OSR.Toolkit Filter Topology
open scoped BigOperators

variable {K : Type} [NontriviallyNormedField K] [CharZero K]
  {I : FieldInterpretation K} {P : PowerExtension I}
  {F : K → K → K → K → K} {Off : K → Prop}

/-- A ratio of regular powers of proportional bases is locally constant. -/
theorem proportional_power_ratio (L : InterpretationLaws I P) {Y V : K → K}
    {p t η : K} (hY : HasLogarithmicDerivativeAt Y η t)
    (hV : HasLogarithmicDerivativeAt V η t) (h1 : P.powDefined (Y t) p)
    (h2 : P.powDefined (V t) p) :
    HasDerivAt (fun x => P.pow (Y x) p / P.pow (V x) p) 0 t := by
  simpa only [div_eq_mul_inv] using
    ((hY.pow L h1).mul (hV.pow L h2).inv).hasDerivAt_zero (add_neg_cancel _)

noncomputable def positiveCoefficient (c : K) (N i : ℕ) : K :=
  (N.choose i : K) * (-c)^(N-i)

noncomputable def positiveTerm (F : K → K → K → K → K) (c p q : K) (N i : ℕ) (w z : K) : K := by
  classical
  let C := positiveCoefficient c N i
  exact if C = 0 then 0 else
    C * (w^(i+1) / ((i+1 : ℕ) : K) * F (-p) (((i+1 : ℕ) : K) / q) (((i+1 : ℕ) : K) / q + 1) z)

private theorem positive_term_deriv (L : InterpretationLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) {a b c p q w : K} {N i : ℕ}
    (hq0 : q ≠ 0) (hq : P.powDefined w q)
    (ho : Off (- (b/a) * P.pow w q))
    (hr : positiveCoefficient c N i ≠ 0 → ¬IsNonpositiveInteger (((i+1 : ℕ) : K) / q)) :
    HasDerivAt (fun v => positiveTerm F c p q N i v (-(b/a)*P.pow v q))
      (positiveCoefficient c N i * (w^i * P.pow (1 - (-(b/a)*P.pow w q)) p)) w := by
  classical
  by_cases hs : positiveCoefficient c N i = 0
  · simpa [positiveTerm, hs] using hasDerivAt_const w (0 : K)
  have hw := L.pow.ne_zero _ _ hq
  have hi : (((i+1 : ℕ) : K)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  let y := fun v : K => v^(i+1) / ((i+1 : ℕ) : K)
  let z := fun v => -(b/a) * P.pow v q
  let r := q / w
  have hy0 : HasDerivAt y (w^i) w := by
    refine ((hasDerivAt_pow (i+1) w).div_const (((i+1 : ℕ) : K))).congr_deriv ?_
    rw [Nat.add_sub_cancel, mul_comm, mul_div_cancel_right₀ _ hi]
  have hy : ((i+1 : ℕ) : K) / q * r * y w = w^i := by
    dsimp [r, y]
    rw [pow_succ]
    field_simp
  have hz : HasDerivAt z (r * z w) w := by
    refine ((L.pow.hasDerivAt_pow_div hq).const_mul (-(b/a))).congr_deriv ?_
    dsimp [r, z]
    ring
  have hF := H.hasDerivAt_factor_mul (p := p) (y := y) (z := z)
    (hr hs) rfl (neg_neg p).symm ho (hy0.congr_deriv hy.symm) hz
  rw [hy] at hF
  simpa only [positiveTerm, if_neg hs, z, y] using hF.const_mul (positiveCoefficient c N i)

private theorem positive_child (L : InterpretationLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) {a b c p q w : K} {N : ℕ}
    (ha : a ≠ 0) (hq0 : q ≠ 0) (hq : P.powDefined w q) :
    let Z := fun u => -(b/a) * P.pow u q
     let T := fun u => a+b*P.pow u q
     P.powDefined (T w) p → P.powDefined (1-Z w) p → Off (Z w) →
     (∀ i ∈ Finset.range (N+1), positiveCoefficient c N i ≠ 0 →
       ¬IsNonpositiveInteger (((i+1 : ℕ) : K) / q)) →
     HasDerivAt (fun v => (P.pow (T v) p / P.pow (1-Z v) p) *
       ∑ i ∈ Finset.range (N+1), positiveTerm F c p q N i v (Z v)) ((w-c)^N * P.pow (T w) p) w := by
  intro Z T ht hv ho hr
  let V := fun v => 1-Z v
  have hn := L.alg.ne_zero _ _ hv
  have hV := L.pow.ne_zero _ _ hv
  have hT := L.pow.ne_zero _ _ ht
  have hW := L.pow.hasDerivAt_pow_div hq
  let D := q * P.pow w q / w
  have DY : HasDerivAt T (b*D) w := (hW.const_mul b).const_add a
  have DV : HasDerivAt V (-(-(b/a)*D)) w := (hW.const_mul (-(b/a))).const_sub 1
  have hrel : T w = a*V w := by dsimp [T, V, Z]; field_simp; ring
  have drel : b*D = a*(-(-(b/a)*D)) := by field_simp
  have eq : b*D * (T w)⁻¹ = (-(-(b/a)*D)) * (V w)⁻¹ := by
    rw [drel, hrel]; field_simp
  have hR := proportional_power_ratio L ((HasLogarithmicDerivativeAt.of_deriv DY hT).congr_logarithmic_derivative eq)
    (HasLogarithmicDerivativeAt.of_deriv DV hV) ht hv
  have hF : HasDerivAt (fun v => ∑ i ∈ Finset.range (N+1), positiveTerm F c p q N i v (Z v))
      (∑ i ∈ Finset.range (N+1), positiveCoefficient c N i * (w^i * P.pow (V w) p)) w :=
    HasDerivAt.fun_sum fun i hi => positive_term_deriv L H hq0 hq ho (hr i hi)
  refine (hR.fun_mul hF).congr_deriv ?_
  simp only [zero_mul, zero_add]
  have hadd : ∑ i ∈ Finset.range (N+1), positiveCoefficient c N i * (w^i * P.pow (V w) p) =
      P.pow (V w) p * (w-c)^N := by
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold positiveCoefficient
    ring
  rw [hadd]
  change P.pow (V w) p ≠ 0 at hn
  field_simp [hn]

noncomputable def positiveArgument (P : PowerExtension I) (a b q w : K) : K :=
  -(b/a)*P.pow w q

def PositiveLatticeStatement (P : PowerExtension I) (F : K → K → K → K → K) (Off : K → Prop) : Prop :=
  ∀ (a b c d e m n p q t : K) (N : ℕ),
    a ≠ 0 → d ≠ 0 → n ≠ 0 → q ≠ 0 → m+1 = ((N+1 : ℕ) : K)*n →
    P.powDefined t n → P.powDefined (e*t) m →
    let W := innerBase P c d n
    let Z := positiveArgument P a b q
    let T := fun w => a+b*P.pow w q
    P.powDefined (W t) q → P.powDefined (T (W t)) p →
    P.powDefined (1-Z (W t)) p → Off (Z (W t)) →
    (∀ i ∈ Finset.range (N+1), positiveCoefficient c N i ≠ 0 →
      ¬IsNonpositiveInteger (((i+1 : ℕ) : K) / q)) →
    HasDerivAt (fun x => latticeScale P e m n (((N+1 : ℕ) : ℤ)) x *
      (P.pow (T (W x)) p / P.pow (1-Z (W x)) p) / (n*d^(N+1)) *
      ∑ i ∈ Finset.range (N+1), positiveTerm F c p q N i (W x) (Z (W x)))
      (P.pow (e*t) m * P.pow (T (W t)) p) t

private theorem positive_lattice (L : InterpretationLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off)
    (S : LatticeStatement P) : PositiveLatticeStatement P F Off := by
  intro a b c d e m n p q t N ha hd hn hq hm hx he W Z T hw ht hv ho hr
  have h := positive_child L H (b := b) (c := c) (N := N) ha hq hw ht hv ho hr
  have hG := S a b c d e m n p q t (((N+1 : ℕ) : ℤ)) _ hd hn (by push_cast; simpa using hm) hx he hw ht
    (Or.inl (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N))) (by simpa using h)
  refine hG.congr_of_eventuallyEq (.of_forall fun x => ?_)
  simp only [zpow_natCast, Z, W, T, positiveArgument, neg_mul, sub_neg_eq_add]
  ring

theorem positive_lattice_holds_real :
    PositiveLatticeStatement PowerExtension.real realHypergeometric2F1 (· < 1) := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ hypergeometric2F1_allHeadsHaveMeaning_real
  exact positive_lattice (P := PowerExtension.realWithHeads E) (.realWithHeads E) (.real (by simp) hE) lattice_holds_real

theorem positive_lattice_holds_complex :
    PositiveLatticeStatement PowerExtension.complex hypergeometric2F1 (fun z => 1 - z ∈ Complex.slitPlane) := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ hypergeometric2F1_allHeadsHaveMeaning_complex
  exact positive_lattice (P := PowerExtension.complexWithHeads E) (.complexWithHeads E) (.complex (by simp) hE) lattice_holds_complex

end OSR.RubiExtension.ComposedPowers

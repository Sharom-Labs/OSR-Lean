module

public import OSR.Rubi.C1.S1_4_1.Stated2
public import OSR.Toolkit.LinearCombination
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.FlatSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.4.1: substitution of a polynomial

Rules with `y = P(x)`.
-/

namespace OSR.Rubi.S1_4_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule28_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning) (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning) (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) (hI : I.ext.Gives Heads.identity.sym Heads.identityMeaning) (hD : I.ext.Gives Heads.derivative.sym Heads.derivativeMeaning) :
    AntiderivSubstHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals rule28.substs := by
  refine L.subst_flat (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule28] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨hp, hq, hx, hid⟩ := hc
  have pP : Heads.IsPoly (⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩ : PFun 𝕜) := (hP _ _).1 hp.2
  have pQ : Heads.IsPoly (⟨fun v => I.ext.fn "Qr" [v], fun v => I.ext.fnDefined "Qr" [v]⟩ : PFun 𝕜) := (hP _ _).1 hq.2
  have xP := expon_eq hX (f := ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩)
  have xQ := expon_eq hX (f := ⟨fun v => I.ext.fn "Qr" [v], fun v => I.ext.fnDefined "Qr" [v]⟩)
  have cP := coeff_eq hC pP _ xP
  have cQ := coeff_eq hC pQ _ xQ
  have hi := ((hI _ _).1 hid.2 : ∀ v, _ ∧ _ ∧ _ = _)
  obtain ⟨u, hp'⟩ := pP
  obtain ⟨q', hq'⟩ := pQ
  simp only [] at xP xQ cP cQ hi hp' hq'
  have tP : Heads.toPoly (fun v => I.ext.fn "Pq" [v]) = u := Heads.toPoly_eq fun v => (hp' v).2
  have fP : (fun v => I.ext.fn "Pq" [v]) = fun v => u.eval v := funext fun v => (hp' v).2
  have m0 : u.natDegree ≠ 0 := by
    intro h0
    have h := hx.2.2
    rw [show I.ext.bind ⟨"rubi1", "Expon"⟩ [fun v => I.ext.fn "Qr" [v]] [] = _ from xQ,
      show I.ext.bind ⟨"rubi1", "Expon"⟩ [fun v => I.ext.fn "Pq" [v]] [] = _ from xP, tP, h0] at h
    have h' : ((Heads.toPoly (fun v => I.ext.fn "Qr" [v])).natDegree + 1 : 𝕜) = 0 := by rw [h]; simp
    exact Nat.cast_add_one_ne_zero _ h'
  have l0 : u.coeff u.natDegree ≠ 0 := fun h => m0 (by rw [Polynomial.leadingCoeff_eq_zero.1 h]; simp)
  have hu : ∀ v, HasDerivAt (fun v => I.ext.fn "Pq" [v]) (u.derivative.eval v) v := fun v => fP ▸ u.hasDerivAt v
  have hi := hi t
  simp only [Heads.exponent, Heads.coefficient] at xP xQ cP cQ
  rw [tP] at xP cP
  have hd : I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "Pq" [v]] [t] = u.derivative.eval t :=
    (hD.1 _ _).trans (hu t).deriv
  simp only [hd] at hi
  have hi := hi.2.2
  have hyt := hF.self_of_nhds
  have hK : (u.natDegree : 𝕜) * u.coeff u.natDegree ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 m0) l0
  have hK' : I.ext.bind ⟨"rubi1", "Expon"⟩ [fun v => I.ext.fn "Pq" [v]] [] * I.ext.bind ⟨"rubi1", "Coeff"⟩ [fun v => I.ext.fn "Pq" [v]]
      [I.ext.bind ⟨"rubi1", "Expon"⟩ [fun v => I.ext.fn "Pq" [v]] []] ≠ 0 := by rw [cP.2, xP]; exact hK
  have hd := hu t
  rw [show I.ext.fn "Pq" [t] = u.eval t from (hp' t).2] at hyt ⊢
  refine ⟨_, _, Eventually.of_forall fun v => ⟨(hp' v).1, ⟨⟨hx.1, hq.1, cQ.1⟩, ⟨hx.2.1, hx.2.1, hp.1, cP.1⟩, hK'⟩, rfl⟩, hd, ?_, ?_⟩
  · have h1 := hyt.2.1.2
    have hc := ((strict_pow L.pow (hasStrictDerivAt_id _) h1).hasDerivAt.continuousAt.const_mul b).const_add a
    exact (L.pow.defined_nhds _ _ h1).and (hc.eventually (L.pow.defined_nhds _ _ hyt.2.2))
  · generalize I.ext.bind ⟨"rubi1", "Expon"⟩ [fun v => I.ext.fn "Pq" [v]] [] * I.ext.bind _ _ _ = K at hi hK' ⊢
    generalize I.ext.bind ⟨"rubi1", "Coeff"⟩ [fun v => I.ext.fn "Qr" [v]] _ = c' at hi ⊢
    generalize P.pow (_ + _) p = F
    field_simp
    linear_combination -F * hi

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads, Heads.polyQ, Heads.coefficient, Heads.exponent, Heads.identity, Heads.derivative], fun E hE =>
    rule28_subst (Laws.realWith E) (hE Heads.polyQ (by simp [rule28.heads]) _ rfl) (hE Heads.coefficient (by simp [rule28.heads]) _ rfl) (hE Heads.exponent (by simp [rule28.heads]) _ rfl) (hE Heads.identity (by simp [rule28.heads]) _ rfl) (hE Heads.derivative (by simp [rule28.heads]) _ rfl)⟩

theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  ⟨by simp [Supported, rule28.heads, Heads.polyQ, Heads.coefficient, Heads.exponent, Heads.identity, Heads.derivative], fun E hE =>
    rule28_subst (Laws.complexWith E) (hE Heads.polyQ (by simp [rule28.heads]) _ rfl) (hE Heads.coefficient (by simp [rule28.heads]) _ rfl) (hE Heads.exponent (by simp [rule28.heads]) _ rfl) (hE Heads.identity (by simp [rule28.heads]) _ rfl) (hE Heads.derivative (by simp [rule28.heads]) _ rfl)⟩

theorem rule29_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning) (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning) (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) (hI : I.ext.Gives Heads.identity.sym Heads.identityMeaning) (hD : I.ext.Gives Heads.derivative.sym Heads.derivativeMeaning) :
    AntiderivSubstHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals rule29.substs := by
  refine L.subst_flat (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule29] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain ⟨hn2, hp, hq, hx, hid⟩ := hc
  subst hn2
  have pP : Heads.IsPoly (⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩ : PFun 𝕜) := (hP _ _).1 hp.2
  have pQ : Heads.IsPoly (⟨fun v => I.ext.fn "Qr" [v], fun v => I.ext.fnDefined "Qr" [v]⟩ : PFun 𝕜) := (hP _ _).1 hq.2
  have xP := expon_eq hX (f := ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩)
  have xQ := expon_eq hX (f := ⟨fun v => I.ext.fn "Qr" [v], fun v => I.ext.fnDefined "Qr" [v]⟩)
  have cP := coeff_eq hC pP _ xP
  have cQ := coeff_eq hC pQ _ xQ
  have hi := ((hI _ _).1 hid.2 : ∀ v, _ ∧ _ ∧ _ = _)
  obtain ⟨u, hp'⟩ := pP
  obtain ⟨q', hq'⟩ := pQ
  simp only [] at xP xQ cP cQ hi hp' hq'
  have tP : Heads.toPoly (fun v => I.ext.fn "Pq" [v]) = u := Heads.toPoly_eq fun v => (hp' v).2
  have fP : (fun v => I.ext.fn "Pq" [v]) = fun v => u.eval v := funext fun v => (hp' v).2
  have m0 : u.natDegree ≠ 0 := by
    intro h0
    have h := hx.2.2
    rw [show I.ext.bind ⟨"rubi1", "Expon"⟩ [fun v => I.ext.fn "Qr" [v]] [] = _ from xQ,
      show I.ext.bind ⟨"rubi1", "Expon"⟩ [fun v => I.ext.fn "Pq" [v]] [] = _ from xP, tP, h0] at h
    have h' : ((Heads.toPoly (fun v => I.ext.fn "Qr" [v])).natDegree + 1 : 𝕜) = 0 := by rw [h]; simp
    exact Nat.cast_add_one_ne_zero _ h'
  have l0 : u.coeff u.natDegree ≠ 0 := fun h => m0 (by rw [Polynomial.leadingCoeff_eq_zero.1 h]; simp)
  have hu : ∀ v, HasDerivAt (fun v => I.ext.fn "Pq" [v]) (u.derivative.eval v) v := fun v => fP ▸ u.hasDerivAt v
  have hi := hi t
  simp only [Heads.exponent, Heads.coefficient] at xP xQ cP cQ
  rw [tP] at xP cP
  have hd : I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "Pq" [v]] [t] = u.derivative.eval t :=
    (hD.1 _ _).trans (hu t).deriv
  simp only [hd] at hi
  have hi := hi.2.2
  have hyt := hF.self_of_nhds
  have hK : (u.natDegree : 𝕜) * u.coeff u.natDegree ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 m0) l0
  have hK' : I.ext.bind ⟨"rubi1", "Expon"⟩ [fun v => I.ext.fn "Pq" [v]] [] * I.ext.bind ⟨"rubi1", "Coeff"⟩ [fun v => I.ext.fn "Pq" [v]]
      [I.ext.bind ⟨"rubi1", "Expon"⟩ [fun v => I.ext.fn "Pq" [v]] []] ≠ 0 := by rw [cP.2, xP]; exact hK
  have hd := hu t
  rw [show I.ext.fn "Pq" [t] = u.eval t from (hp' t).2] at hyt ⊢
  refine ⟨_, _, Eventually.of_forall fun v => ⟨(hp' v).1, ⟨⟨hx.1, hq.1, cQ.1⟩, ⟨hx.2.1, hx.2.1, hp.1, cP.1⟩, hK'⟩, rfl⟩, hd, ?_, ?_⟩
  · have h1 := hyt.2.1.1.2
    have h2 := hyt.2.1.2.2
    have hc := ((strict_pow L.pow (hasStrictDerivAt_id _) h1).hasDerivAt.continuousAt.const_mul b).const_add a |>.add
      ((strict_pow L.pow (hasStrictDerivAt_id _) h2).hasDerivAt.continuousAt.const_mul c)
    exact ((L.pow.defined_nhds _ _ h1).and ((L.pow.defined_nhds _ _ h2).mono fun _ h => .inr h)).and (hc.eventually (L.pow.defined_nhds _ _ hyt.2.2))
  · generalize I.ext.bind ⟨"rubi1", "Expon"⟩ [fun v => I.ext.fn "Pq" [v]] [] * I.ext.bind _ _ _ = K at hi hK' ⊢
    generalize I.ext.bind ⟨"rubi1", "Coeff"⟩ [fun v => I.ext.fn "Qr" [v]] _ = c' at hi ⊢
    generalize P.pow (_ + _) p = F
    field_simp
    linear_combination -F * hi

theorem rule29_v2fractional_real : CRule.HoldsFX rule29.heads rule29 .real :=
  ⟨by simp [Supported, rule29.heads, Heads.polyQ, Heads.coefficient, Heads.exponent, Heads.identity, Heads.derivative], fun E hE =>
    rule29_subst (Laws.realWith E) (hE Heads.polyQ (by simp [rule29.heads]) _ rfl) (hE Heads.coefficient (by simp [rule29.heads]) _ rfl) (hE Heads.exponent (by simp [rule29.heads]) _ rfl) (hE Heads.identity (by simp [rule29.heads]) _ rfl) (hE Heads.derivative (by simp [rule29.heads]) _ rfl)⟩

theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex :=
  ⟨by simp [Supported, rule29.heads, Heads.polyQ, Heads.coefficient, Heads.exponent, Heads.identity, Heads.derivative], fun E hE =>
    rule29_subst (Laws.complexWith E) (hE Heads.polyQ (by simp [rule29.heads]) _ rfl) (hE Heads.coefficient (by simp [rule29.heads]) _ rfl) (hE Heads.exponent (by simp [rule29.heads]) _ rfl) (hE Heads.identity (by simp [rule29.heads]) _ rfl) (hE Heads.derivative (by simp [rule29.heads]) _ rfl)⟩

end OSR.Rubi.S1_4_1

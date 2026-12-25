module

public import OSR.Heads.ImaginaryUnit
public import OSR.Rubi.C4.S4_7_8.StatedAngleExponential
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.ImaginaryLogarithmFactor
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffCutWeights
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.7.8: trigonometric functions of `a + b ln x` in terms of powers of `x` -/

namespace OSR.Rubi.S4_7_8

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule29_offCut_terms (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule29_offCut.heads) :
    AntiderivRecHoldsF (offLog E) (offLogPower E) "x" rule29_offCut.conditions rule29_offCut.body rule29_offCut.result rule29_offCut.integrals := by
  have hι : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine (Laws.offLog E).linear (by decide) fun env hc x hF => ?_
  simp only [rule29_offCut, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, hι, hιd] at hc hF ⊢
  simp only [show ∀ u, (offLog E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (offLog E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (offLog E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (offLog E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have hx : ∀ q, (offLogPower E).powDefined x q := fun _ => .inl h1
  obtain ⟨h4, h5⟩ := tan_eq_powers a b d h1 ((Laws.offLog E).fn.tan_ne _ h2)
  have h6 : (Complex.I + -1 * Complex.I * Complex.exp (2 * Complex.I * a * d) *
      (offLogPower E).pow x (2 * Complex.I * b * d)) * (1 + Complex.exp (2 * Complex.I * a * d) *
      (offLogPower E).pow x (2 * Complex.I * b * d))⁻¹ =
      (offLog E).tan (d * (a + b * Complex.log x)) := h5.trans ((Laws.offLog E).fn.tan_eq _).symm
  rw [h6]
  exact ⟨⟨⟨hx _, hx _, h4⟩, h3⟩, rfl⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule29_offCut_v2fractional_complex : CRule.HoldsFX rule29_offCut.heads rule29_offCut .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule29_offCut.heads, Heads.imaginaryUnit])
    (fun _ _ => cutThin_of_moves (by decide)) rule29_offCut_terms

theorem rule30_offCut_terms (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule30_offCut.heads) :
    AntiderivRecHoldsF (offLog E) (offLogPower E) "x" rule30_offCut.conditions rule30_offCut.body rule30_offCut.result rule30_offCut.integrals := by
  have hι : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine (Laws.offLog E).linear (by decide) fun env hc x hF => ?_
  simp only [rule30_offCut, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, hι, hιd] at hc hF ⊢
  simp only [show ∀ u, (offLog E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (offLog E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (offLog E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (offLog E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have hx : ∀ q, (offLogPower E).powDefined x q := fun _ => .inl h1
  obtain ⟨h4, h5⟩ := cot_eq_powers a b d h1 ((Laws.offLog E).fn.cot_ne _ h2)
  have h6 : (-1 * Complex.I + -1 * Complex.I * Complex.exp (2 * Complex.I * a * d) *
      (offLogPower E).pow x (2 * Complex.I * b * d)) * (1 + -1 * Complex.exp (2 * Complex.I * a * d) *
      (offLogPower E).pow x (2 * Complex.I * b * d))⁻¹ =
      (offLog E).fn .cot (d * (a + b * Complex.log x)) := h5.trans ((Laws.offLog E).fn.cot_eq _).symm
  rw [h6]
  exact ⟨⟨⟨hx _, hx _, h4⟩, h3⟩, rfl⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule30_offCut_v2fractional_complex : CRule.HoldsFX rule30_offCut.heads rule30_offCut .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule30_offCut.heads, Heads.imaginaryUnit])
    (fun _ _ => cutThin_of_moves (by decide)) rule30_offCut_terms

theorem rule33_offCut_terms (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule33_offCut.heads) :
    AntiderivRecHoldsF (offLog E) (offLogPower E) "x" rule33_offCut.conditions rule33_offCut.body rule33_offCut.result rule33_offCut.integrals := by
  have hι : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine (Laws.offLog E).linear (by decide) fun env hc x hF => ?_
  simp only [rule33_offCut, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, hι, hιd] at hc hF ⊢
  simp only [show ∀ u, (offLog E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (offLog E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (offLog E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (offLog E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨h0, ⟨h1, h2⟩, h3⟩ := hF
  have hx : ∀ q, (offLogPower E).powDefined x q := fun _ => .inl h1
  obtain ⟨h4, h5⟩ := tan_eq_powers a b d h1 ((Laws.offLog E).fn.tan_ne _ h2)
  have h6 : (Complex.I + -1 * Complex.I * Complex.exp (2 * Complex.I * a * d) *
      (offLogPower E).pow x (2 * Complex.I * b * d)) * (1 + Complex.exp (2 * Complex.I * a * d) *
      (offLogPower E).pow x (2 * Complex.I * b * d))⁻¹ =
      (offLog E).tan (d * (a + b * Complex.log x)) := h5.trans ((Laws.offLog E).fn.tan_eq _).symm
  rw [h6]
  exact ⟨⟨h0, ⟨hx _, hx _, h4⟩, h3⟩, rfl⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule33_offCut_v2fractional_complex : CRule.HoldsFX rule33_offCut.heads rule33_offCut .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule33_offCut.heads, Heads.imaginaryUnit])
    (fun _ _ => cutThin_of_moves (by decide)) rule33_offCut_terms

theorem rule34_offCut_terms (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule34_offCut.heads) :
    AntiderivRecHoldsF (offLog E) (offLogPower E) "x" rule34_offCut.conditions rule34_offCut.body rule34_offCut.result rule34_offCut.integrals := by
  have hι : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine (Laws.offLog E).linear (by decide) fun env hc x hF => ?_
  simp only [rule34_offCut, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, hι, hιd] at hc hF ⊢
  simp only [show ∀ u, (offLog E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (offLog E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (offLog E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (offLog E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨h0, ⟨h1, h2⟩, h3⟩ := hF
  have hx : ∀ q, (offLogPower E).powDefined x q := fun _ => .inl h1
  obtain ⟨h4, h5⟩ := cot_eq_powers a b d h1 ((Laws.offLog E).fn.cot_ne _ h2)
  have h6 : (-1 * Complex.I + -1 * Complex.I * Complex.exp (2 * Complex.I * a * d) *
      (offLogPower E).pow x (2 * Complex.I * b * d)) * (1 + -1 * Complex.exp (2 * Complex.I * a * d) *
      (offLogPower E).pow x (2 * Complex.I * b * d))⁻¹ =
      (offLog E).fn .cot (d * (a + b * Complex.log x)) := h5.trans ((Laws.offLog E).fn.cot_eq _).symm
  rw [h6]
  exact ⟨⟨h0, ⟨hx _, hx _, h4⟩, h3⟩, rfl⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule34_offCut_v2fractional_complex : CRule.HoldsFX rule34_offCut.heads rule34_offCut .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule34_offCut.heads, Heads.imaginaryUnit])
    (fun _ _ => cutThin_of_moves (by decide)) rule34_offCut_terms

theorem rule37_offCut_terms (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule37_offCut.heads) :
    AntiderivRecHoldsF (offLog E) (offLogPower E) "x" rule37_offCut.conditions rule37_offCut.body rule37_offCut.result rule37_offCut.integrals := by
  have hι : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine (Laws.offLog E).linear (by decide) fun env hc x hF => ?_
  simp only [rule37_offCut, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, hι, hιd] at hc hF ⊢
  simp only [show ∀ u, (offLog E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (offLog E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (offLog E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (offLog E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have hx : ∀ q, (offLogPower E).powDefined x q := fun _ => .inl h1
  obtain ⟨k, rfl⟩ := hc
  have h8 := (Laws.offLog E).fn.sec_ne _ h2
  obtain ⟨h4, h5⟩ := sec_zpow_eq_powers a b d k h1 h8
  have q1 := (Laws.offLog E).int_pow (v := 1 + Complex.exp (2 * Complex.I * a * d) *
    (offLogPower E).pow x (2 * Complex.I * b * d)) (e := (k : ℂ)) k h4 rfl rfl
  have q2 := (Laws.offLog E).int_pow (v := (2 : ℂ)) (e := (k : ℂ)) k two_ne_zero rfl rfl
  have q3 := (Laws.offLog E).int_pow (e := (k : ℂ)) k ((Laws.offLog E).pow.ne_zero _ _ h3) rfl rfl
  rw [q1.2, q2.2, q3.2, (Laws.offLog E).fn.sec_eq]
  exact ⟨⟨hx _, ⟨hx _, q1.1⟩, zpow_ne_zero k h4⟩, q2.1, h5⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule37_offCut_v2fractional_complex : CRule.HoldsFX rule37_offCut.heads rule37_offCut .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule37_offCut.heads, Heads.imaginaryUnit])
    (fun _ _ => cutThin_of_moves (by decide)) rule37_offCut_terms

theorem rule38_offCut_terms (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule38_offCut.heads) :
    AntiderivRecHoldsF (offLog E) (offLogPower E) "x" rule38_offCut.conditions rule38_offCut.body rule38_offCut.result rule38_offCut.integrals := by
  have hι : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine (Laws.offLog E).linear (by decide) fun env hc x hF => ?_
  simp only [rule38_offCut, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, hι, hιd] at hc hF ⊢
  simp only [show ∀ u, (offLog E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (offLog E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (offLog E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (offLog E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have hx : ∀ q, (offLogPower E).powDefined x q := fun _ => .inl h1
  obtain ⟨k, rfl⟩ := hc
  have h8 := (Laws.offLog E).fn.csc_ne _ h2
  obtain ⟨h4, h5⟩ := csc_zpow_eq_powers a b d k h1 h8
  have q1 := (Laws.offLog E).int_pow (v := 1 + -1 * Complex.exp (2 * Complex.I * a * d) *
    (offLogPower E).pow x (2 * Complex.I * b * d)) (e := (k : ℂ)) k h4 rfl rfl
  have q2 := (Laws.offLog E).int_pow (v := -2 * Complex.I) (e := (k : ℂ)) k (mul_ne_zero (by norm_num) Complex.I_ne_zero) rfl rfl
  have q3 := (Laws.offLog E).int_pow (e := (k : ℂ)) k ((Laws.offLog E).pow.ne_zero _ _ h3) rfl rfl
  rw [q1.2, q2.2, q3.2, (Laws.offLog E).fn.csc_eq]
  exact ⟨⟨hx _, ⟨hx _, q1.1⟩, zpow_ne_zero k h4⟩, q2.1, h5⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule38_offCut_v2fractional_complex : CRule.HoldsFX rule38_offCut.heads rule38_offCut .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule38_offCut.heads, Heads.imaginaryUnit])
    (fun _ _ => cutThin_of_moves (by decide)) rule38_offCut_terms

theorem rule43_offCut_terms (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule43_offCut.heads) :
    AntiderivRecHoldsF (offLog E) (offLogPower E) "x" rule43_offCut.conditions rule43_offCut.body rule43_offCut.result rule43_offCut.integrals := by
  have hι : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine (Laws.offLog E).linear (by decide) fun env hc x hF => ?_
  simp only [rule43_offCut, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, hι, hιd] at hc hF ⊢
  simp only [show ∀ u, (offLog E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (offLog E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (offLog E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (offLog E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨h0, ⟨h1, h2⟩, h3⟩ := hF
  have hx : ∀ q, (offLogPower E).powDefined x q := fun _ => .inl h1
  obtain ⟨k, rfl⟩ := hc
  have h8 := (Laws.offLog E).fn.sec_ne _ h2
  obtain ⟨h4, h5⟩ := sec_zpow_eq_powers a b d k h1 h8
  have q1 := (Laws.offLog E).int_pow (v := 1 + Complex.exp (2 * Complex.I * a * d) *
    (offLogPower E).pow x (2 * Complex.I * b * d)) (e := (k : ℂ)) k h4 rfl rfl
  have q2 := (Laws.offLog E).int_pow (v := (2 : ℂ)) (e := (k : ℂ)) k two_ne_zero rfl rfl
  have q3 := (Laws.offLog E).int_pow (e := (k : ℂ)) k ((Laws.offLog E).pow.ne_zero _ _ h3) rfl rfl
  rw [q1.2, q2.2, q3.2, (Laws.offLog E).fn.sec_eq]
  exact ⟨⟨⟨h0, hx _⟩, ⟨hx _, q1.1⟩, zpow_ne_zero k h4⟩, q2.1, by
    have h9 := congrArg ((offLogPower E).pow (e * x) m * ·) h5
    refine Eq.trans ?_ h9
    change _ * (_ * _ * _) = _ * (_ * (_ * _))
    simp only [show ∀ u q, (offLogPower E).pow u q = u ^ q from fun _ _ => rfl]
    ring⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule43_offCut_v2fractional_complex : CRule.HoldsFX rule43_offCut.heads rule43_offCut .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule43_offCut.heads, Heads.imaginaryUnit])
    (fun _ _ => cutThin_of_moves (by decide)) rule43_offCut_terms

theorem rule44_offCut_terms (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule44_offCut.heads) :
    AntiderivRecHoldsF (offLog E) (offLogPower E) "x" rule44_offCut.conditions rule44_offCut.body rule44_offCut.result rule44_offCut.integrals := by
  have hι : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine (Laws.offLog E).linear (by decide) fun env hc x hF => ?_
  simp only [rule44_offCut, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, hι, hιd] at hc hF ⊢
  simp only [show ∀ u, (offLog E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (offLog E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (offLog E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (offLog E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨h0, ⟨h1, h2⟩, h3⟩ := hF
  have hx : ∀ q, (offLogPower E).powDefined x q := fun _ => .inl h1
  obtain ⟨k, rfl⟩ := hc
  have h8 := (Laws.offLog E).fn.csc_ne _ h2
  obtain ⟨h4, h5⟩ := csc_zpow_eq_powers a b d k h1 h8
  have q1 := (Laws.offLog E).int_pow (v := 1 + -1 * Complex.exp (2 * Complex.I * a * d) *
    (offLogPower E).pow x (2 * Complex.I * b * d)) (e := (k : ℂ)) k h4 rfl rfl
  have q2 := (Laws.offLog E).int_pow (v := -2 * Complex.I) (e := (k : ℂ)) k (mul_ne_zero (by norm_num) Complex.I_ne_zero) rfl rfl
  have q3 := (Laws.offLog E).int_pow (e := (k : ℂ)) k ((Laws.offLog E).pow.ne_zero _ _ h3) rfl rfl
  rw [q1.2, q2.2, q3.2, (Laws.offLog E).fn.csc_eq]
  exact ⟨⟨⟨h0, hx _⟩, ⟨hx _, q1.1⟩, zpow_ne_zero k h4⟩, q2.1, by
    have h9 := congrArg ((offLogPower E).pow (e * x) m * ·) h5
    refine Eq.trans ?_ h9
    change _ * (_ * _ * _) = _ * (_ * (_ * _))
    simp only [show ∀ u q, (offLogPower E).pow u q = u ^ q from fun _ _ => rfl]
    ring⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule44_offCut_v2fractional_complex : CRule.HoldsFX rule44_offCut.heads rule44_offCut .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule44_offCut.heads, Heads.imaginaryUnit])
    (fun _ _ => cutThin_of_moves (by decide)) rule44_offCut_terms

theorem rule5_offCut_terms (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule5_offCut.heads) :
    AntiderivRecHoldsF (offLog E) (offLogPower E) "x" rule5_offCut.conditions rule5_offCut.body rule5_offCut.result rule5_offCut.integrals := by
  refine (Laws.offLog E).linear (by decide) fun env hc x hF => ?_
  simp only [rule5_offCut, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  simp only [show ∀ u, (offLog E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (offLog E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (offLog E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (offLog E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  obtain ⟨h1, h3⟩ := hF
  have hx : ∀ q, (offLogPower E).powDefined x q := fun _ => .inl h1
  obtain ⟨⟨k, rfl⟩, hq⟩ := hc
  have hm : (1 : ℂ) ≠ 0 := one_ne_zero
  have hq2 : (b * d * k) ^ 2 = -1 ^ 2 := by linear_combination hq
  have hbdk : b * d * k ≠ 0 := fun h => by
    rw [h] at hq2
    exact pow_ne_zero 2 hm (by linear_combination hq2)
  have hk := right_ne_zero_of_mul hbdk
  have hd := right_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hD := exponential_difference E (a := a) (b := b) (d := d) (M := 1) hk hm (by linear_combination hq) h1
  simp only [inv_one, mul_one] at hD
  have h6 : Complex.exp (a * b * d ^ 2 * k) * (offLogPower E).pow x (-1 * (k : ℂ)⁻¹) +
      -1 * Complex.exp (-1 * a * b * d ^ 2 * k) * (offLogPower E).pow x (1 * (k : ℂ)⁻¹) =
      2 * b * d * k * Complex.sin (d * (a + b * Complex.log x)) := by
    have h7 := hD.1
    simp only [one_mul] at h7 ⊢
    exact h7
  have hS : Complex.sin (d * (a + b * Complex.log x)) ≠ 0 := (Laws.offLog E).pow.ne_zero _ _ h3
  have hc0 : 2 * b * d * k ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb) hd) hk)
  have q1 := (Laws.offLog E).int_pow (v := (2 : ℂ)) (e := (k : ℂ)) k two_ne_zero rfl rfl
  have q2 := (Laws.offLog E).int_pow (e := (k : ℂ)) k hb rfl rfl
  have q3 := (Laws.offLog E).int_pow (e := (k : ℂ)) k hd rfl rfl
  have q4 := (Laws.offLog E).int_pow (e := (k : ℂ)) k hk rfl rfl
  have q5 := (Laws.offLog E).int_pow (e := (k : ℂ)) k (mul_ne_zero hc0 hS) rfl rfl
  have q6 := (Laws.offLog E).int_pow (e := (k : ℂ)) k hS rfl rfl
  rw [h6, q1.2, q2.2, q3.2, q4.2, q5.2, q6.2]
  refine ⟨⟨⟨⟨hk, hx _⟩, hk, hx _⟩, q5.1⟩, ⟨⟨⟨⟨q1.1, q2.1⟩, q3.1⟩, q4.1⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero k two_ne_zero) (zpow_ne_zero k hb))
    (zpow_ne_zero k hd)) (zpow_ne_zero k hk)⟩, ?_⟩
  have a1 := zpow_ne_zero k (two_ne_zero (α := ℂ))
  have a2 := zpow_ne_zero k hb
  have a3 := zpow_ne_zero k hd
  have a4 := zpow_ne_zero k hk
  simp only [mul_zpow, inv_zpow]
  field_simp

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule5_offCut_v2fractional_complex : CRule.HoldsFX rule5_offCut.heads rule5_offCut .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule5_offCut.heads])
    (fun _ _ => cutThin_of_moves (by decide)) rule5_offCut_terms

theorem rule6_offCut_terms (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule6_offCut.heads) :
    AntiderivRecHoldsF (offLog E) (offLogPower E) "x" rule6_offCut.conditions rule6_offCut.body rule6_offCut.result rule6_offCut.integrals := by
  refine (Laws.offLog E).linear (by decide) fun env hc x hF => ?_
  simp only [rule6_offCut, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  simp only [show ∀ u, (offLog E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (offLog E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (offLog E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (offLog E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  obtain ⟨h1, h3⟩ := hF
  have hx : ∀ q, (offLogPower E).powDefined x q := fun _ => .inl h1
  obtain ⟨⟨k, rfl⟩, hq⟩ := hc
  have hm : (1 : ℂ) ≠ 0 := one_ne_zero
  have hq2 : (b * d * k) ^ 2 = -1 ^ 2 := by linear_combination hq
  have hbdk : b * d * k ≠ 0 := fun h => by
    rw [h] at hq2
    exact pow_ne_zero 2 hm (by linear_combination hq2)
  have hk := right_ne_zero_of_mul hbdk
  have hd := right_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hD := exponential_difference E (a := a) (b := b) (d := d) (M := 1) hk hm (by linear_combination hq) h1
  simp only [inv_one, mul_one] at hD
  have h6 : Complex.exp (a * b * d ^ 2 * k) * (offLogPower E).pow x (-1 * (k : ℂ)⁻¹) +
      Complex.exp (-1 * a * b * d ^ 2 * k) * (offLogPower E).pow x (1 * (k : ℂ)⁻¹) =
      (2 : ℂ) * Complex.cos (d * (a + b * Complex.log x)) := by
    have h7 := hD.2
    simp only [one_mul] at h7 ⊢
    exact h7
  have hS : Complex.cos (d * (a + b * Complex.log x)) ≠ 0 := (Laws.offLog E).pow.ne_zero _ _ h3
  have hc0 : (2 : ℂ) ≠ 0 := two_ne_zero
  have q1 := (Laws.offLog E).int_pow (v := (2 : ℂ)) (e := (k : ℂ)) k two_ne_zero rfl rfl
  have q5 := (Laws.offLog E).int_pow (e := (k : ℂ)) k (mul_ne_zero hc0 hS) rfl rfl
  have q6 := (Laws.offLog E).int_pow (e := (k : ℂ)) k hS rfl rfl
  rw [h6, q1.2, q5.2, q6.2]
  refine ⟨⟨⟨⟨hk, hx _⟩, hk, hx _⟩, q5.1⟩, ⟨q1.1, zpow_ne_zero k two_ne_zero⟩, ?_⟩
  have a1 := zpow_ne_zero k (two_ne_zero (α := ℂ))
  simp only [mul_zpow, inv_zpow]
  field_simp

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule6_offCut_v2fractional_complex : CRule.HoldsFX rule6_offCut.heads rule6_offCut .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule6_offCut.heads])
    (fun _ _ => cutThin_of_moves (by decide)) rule6_offCut_terms

theorem rule17_offCut_terms (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule17_offCut.heads) :
    AntiderivRecHoldsF (offLog E) (offLogPower E) "x" rule17_offCut.conditions rule17_offCut.body rule17_offCut.result rule17_offCut.integrals := by
  refine (Laws.offLog E).linear (by decide) fun env hc x hF => ?_
  simp only [rule17_offCut, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  simp only [show ∀ u, (offLog E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (offLog E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (offLog E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (offLog E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨h0, h1, h3⟩ := hF
  have hx : ∀ q, (offLogPower E).powDefined x q := fun _ => .inl h1
  obtain ⟨⟨k, rfl⟩, hq, hm⟩ := hc
  have hq2 : (b * d * k) ^ 2 = -(m + 1) ^ 2 := by linear_combination hq
  have hbdk : b * d * k ≠ 0 := fun h => by
    rw [h] at hq2
    exact pow_ne_zero 2 hm (by linear_combination hq2)
  have hk := right_ne_zero_of_mul hbdk
  have hd := right_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hD := exponential_difference E (a := a) (b := b) (d := d) (M := (m + 1)) hk hm (by linear_combination hq) h1
  have h6 : Complex.exp (a * b * d ^ 2 * k * (m + 1)⁻¹) * (offLogPower E).pow x (-1 * (m + 1) * (k : ℂ)⁻¹) +
      -1 * Complex.exp (-1 * a * b * d ^ 2 * k * (m + 1)⁻¹) * (offLogPower E).pow x ((m + 1) * (k : ℂ)⁻¹) =
      2 * b * d * k * (m + 1)⁻¹ * Complex.sin (d * (a + b * Complex.log x)) := by
    exact hD.1
  have hS : Complex.sin (d * (a + b * Complex.log x)) ≠ 0 := (Laws.offLog E).pow.ne_zero _ _ h3
  have hc0 : 2 * b * d * k * (m + 1)⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb) hd) hk) (inv_ne_zero hm)
  have q1 := (Laws.offLog E).int_pow (v := (2 : ℂ)) (e := (k : ℂ)) k two_ne_zero rfl rfl
  have q2 := (Laws.offLog E).int_pow (e := (k : ℂ)) k hb rfl rfl
  have q3 := (Laws.offLog E).int_pow (e := (k : ℂ)) k hd rfl rfl
  have q4 := (Laws.offLog E).int_pow (e := (k : ℂ)) k hk rfl rfl
  have q7 := (Laws.offLog E).int_pow (e := (k : ℂ)) k hm rfl rfl
  have q5 := (Laws.offLog E).int_pow (e := (k : ℂ)) k (mul_ne_zero hc0 hS) rfl rfl
  have q6 := (Laws.offLog E).int_pow (e := (k : ℂ)) k hS rfl rfl
  rw [h6, q1.2, q2.2, q3.2, q4.2, q7.2, q5.2, q6.2]
  refine ⟨⟨h0, ⟨⟨hm, hk, hx _⟩, hm, hk, hx _⟩, q5.1⟩, ⟨q7.1, ⟨⟨⟨⟨q1.1, q2.1⟩, q3.1⟩, q4.1⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero k two_ne_zero) (zpow_ne_zero k hb))
    (zpow_ne_zero k hd)) (zpow_ne_zero k hk)⟩⟩, ?_⟩
  have a1 := zpow_ne_zero k (two_ne_zero (α := ℂ))
  have a2 := zpow_ne_zero k hb
  have a3 := zpow_ne_zero k hd
  have a4 := zpow_ne_zero k hk
  have a5 := zpow_ne_zero k hm
  simp only [mul_zpow, inv_zpow]
  field_simp

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule17_offCut_v2fractional_complex : CRule.HoldsFX rule17_offCut.heads rule17_offCut .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule17_offCut.heads])
    (fun _ _ => cutThin_of_moves (by decide)) rule17_offCut_terms

theorem rule18_offCut_terms (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule18_offCut.heads) :
    AntiderivRecHoldsF (offLog E) (offLogPower E) "x" rule18_offCut.conditions rule18_offCut.body rule18_offCut.result rule18_offCut.integrals := by
  refine (Laws.offLog E).linear (by decide) fun env hc x hF => ?_
  simp only [rule18_offCut, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  simp only [show ∀ u, (offLog E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (offLog E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (offLog E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (offLog E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨h0, h1, h3⟩ := hF
  have hx : ∀ q, (offLogPower E).powDefined x q := fun _ => .inl h1
  obtain ⟨⟨k, rfl⟩, hq, hm⟩ := hc
  have hq2 : (b * d * k) ^ 2 = -(m + 1) ^ 2 := by linear_combination hq
  have hbdk : b * d * k ≠ 0 := fun h => by
    rw [h] at hq2
    exact pow_ne_zero 2 hm (by linear_combination hq2)
  have hk := right_ne_zero_of_mul hbdk
  have hd := right_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hD := exponential_difference E (a := a) (b := b) (d := d) (M := (m + 1)) hk hm (by linear_combination hq) h1
  have h6 : Complex.exp (a * b * d ^ 2 * k * (m + 1)⁻¹) * (offLogPower E).pow x (-1 * (m + 1) * (k : ℂ)⁻¹) +
      Complex.exp (-1 * a * b * d ^ 2 * k * (m + 1)⁻¹) * (offLogPower E).pow x ((m + 1) * (k : ℂ)⁻¹) =
      (2 : ℂ) * Complex.cos (d * (a + b * Complex.log x)) := by
    exact hD.2
  have hS : Complex.cos (d * (a + b * Complex.log x)) ≠ 0 := (Laws.offLog E).pow.ne_zero _ _ h3
  have hc0 : (2 : ℂ) ≠ 0 := two_ne_zero
  have q1 := (Laws.offLog E).int_pow (v := (2 : ℂ)) (e := (k : ℂ)) k two_ne_zero rfl rfl
  have q5 := (Laws.offLog E).int_pow (e := (k : ℂ)) k (mul_ne_zero hc0 hS) rfl rfl
  have q6 := (Laws.offLog E).int_pow (e := (k : ℂ)) k hS rfl rfl
  rw [h6, q1.2, q5.2, q6.2]
  refine ⟨⟨h0, ⟨⟨hm, hk, hx _⟩, hm, hk, hx _⟩, q5.1⟩, ⟨q1.1, zpow_ne_zero k two_ne_zero⟩, ?_⟩
  have a1 := zpow_ne_zero k (two_ne_zero (α := ℂ))
  simp only [mul_zpow, inv_zpow]
  field_simp

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule18_offCut_v2fractional_complex : CRule.HoldsFX rule18_offCut.heads rule18_offCut .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule18_offCut.heads])
    (fun _ _ => cutThin_of_moves (by decide)) rule18_offCut_terms

end OSR.Rubi.S4_7_8

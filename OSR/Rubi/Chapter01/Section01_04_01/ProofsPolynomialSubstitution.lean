module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules022To061
public import OSR.Toolkit.LinearCombination
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.FlatSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.4.1: substitution of a polynomial

Rules with `y = P(x)`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning) (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) (hI : I.ext.GivesMeaning Heads.identicallyEqual.sym Heads.identicallyEqualMeaning) (hD : I.ext.GivesMeaning Heads.derivative.sym Heads.derivativeMeaning) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution.conditions rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution.body rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution.result rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution.integrals rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution.substs := by
  refine L.substitution_holds_allowing_zero_derivative (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨hp, hq, hx, hid⟩ := hc
  have pP : Heads.IsPolynomialFunction (⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩ : PartialFunction 𝕜) := (hP _ _).1 hp.2
  have pQ : Heads.IsPolynomialFunction (⟨fun v => I.ext.fn "Qr" [v], fun v => I.ext.fnDefined "Qr" [v]⟩ : PartialFunction 𝕜) := (hP _ _).1 hq.2
  have xP := exponent_head_eq_natDegree hX (f := ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩)
  have xQ := exponent_head_eq_natDegree hX (f := ⟨fun v => I.ext.fn "Qr" [v], fun v => I.ext.fnDefined "Qr" [v]⟩)
  have cP := coefficient_head_eq_polynomial_coeff hC pP _ xP
  have cQ := coefficient_head_eq_polynomial_coeff hC pQ _ xQ
  have hi := ((hI _ _).1 hid.2 : ∀ v, _ ∧ _ ∧ _ = _)
  obtain ⟨u, hp'⟩ := pP
  obtain ⟨q', hq'⟩ := pQ
  simp only [] at xP xQ cP cQ hi hp' hq'
  have tP : Heads.polynomialOfFunction (fun v => I.ext.fn "Pq" [v]) = u := Heads.polynomialOfFunction_eq fun v => (hp' v).2
  have fP : (fun v => I.ext.fn "Pq" [v]) = fun v => u.eval v := funext fun v => (hp' v).2
  have m0 : u.natDegree ≠ 0 := by
    intro h0
    have h := hx.2.2
    rw [show I.ext.bind ⟨"rubi1", "Expon"⟩ [fun v => I.ext.fn "Qr" [v]] [] = _ from xQ,
      show I.ext.bind ⟨"rubi1", "Expon"⟩ [fun v => I.ext.fn "Pq" [v]] [] = _ from xP, tP, h0] at h
    have h' : ((Heads.polynomialOfFunction (fun v => I.ext.fn "Qr" [v])).natDegree + 1 : 𝕜) = 0 := by rw [h]; simp
    exact Nat.cast_add_one_ne_zero _ h'
  have l0 : u.coeff u.natDegree ≠ 0 := fun h => m0 (by rw [Polynomial.leadingCoeff_eq_zero.1 h]; simp)
  have hu : ∀ v, HasDerivAt (fun v => I.ext.fn "Pq" [v]) (u.derivative.eval v) v := fun v => fP ▸ u.hasDerivAt v
  have hi := hi t
  simp only [Heads.polynomialDegree, Heads.polynomialCoefficient] at xP xQ cP cQ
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
    have hc := ((hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id _) h1).hasDerivAt.continuousAt.const_mul b).const_add a
    exact (L.pow.defined_nhds _ _ h1).and (hc.eventually (L.pow.defined_nhds _ _ hyt.2.2))
  · generalize I.ext.bind ⟨"rubi1", "Expon"⟩ [fun v => I.ext.fn "Pq" [v]] [] * I.ext.bind _ _ _ = K at hi hK' ⊢
    generalize I.ext.bind ⟨"rubi1", "Coeff"⟩ [fun v => I.ext.fn "Qr" [v]] _ = c' at hi ⊢
    generalize P.pow (_ + _) p = F
    field_simp
    linear_combination -F * hi

theorem rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution.heads rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.identicallyEqual, Heads.derivative], fun E hE =>
    rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution.heads]) _ rfl) (hE Heads.derivative (by simp [rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution.heads]) _ rfl)⟩

theorem rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution.heads rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.identicallyEqual, Heads.derivative], fun E hE =>
    rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution.heads]) _ rfl) (hE Heads.derivative (by simp [rubi01_04_01Rule028PolynomialTimesPowerOfBinomialInPolynomialSubstitution.heads]) _ rfl)⟩

theorem rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning) (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) (hI : I.ext.GivesMeaning Heads.identicallyEqual.sym Heads.identicallyEqualMeaning) (hD : I.ext.GivesMeaning Heads.derivative.sym Heads.derivativeMeaning) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution.conditions rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution.body rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution.result rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution.integrals rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution.substs := by
  refine L.substitution_holds_allowing_zero_derivative (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p at hc hF ⊢
  obtain ⟨hn2, hp, hq, hx, hid⟩ := hc
  subst hn2
  have pP : Heads.IsPolynomialFunction (⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩ : PartialFunction 𝕜) := (hP _ _).1 hp.2
  have pQ : Heads.IsPolynomialFunction (⟨fun v => I.ext.fn "Qr" [v], fun v => I.ext.fnDefined "Qr" [v]⟩ : PartialFunction 𝕜) := (hP _ _).1 hq.2
  have xP := exponent_head_eq_natDegree hX (f := ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩)
  have xQ := exponent_head_eq_natDegree hX (f := ⟨fun v => I.ext.fn "Qr" [v], fun v => I.ext.fnDefined "Qr" [v]⟩)
  have cP := coefficient_head_eq_polynomial_coeff hC pP _ xP
  have cQ := coefficient_head_eq_polynomial_coeff hC pQ _ xQ
  have hi := ((hI _ _).1 hid.2 : ∀ v, _ ∧ _ ∧ _ = _)
  obtain ⟨u, hp'⟩ := pP
  obtain ⟨q', hq'⟩ := pQ
  simp only [] at xP xQ cP cQ hi hp' hq'
  have tP : Heads.polynomialOfFunction (fun v => I.ext.fn "Pq" [v]) = u := Heads.polynomialOfFunction_eq fun v => (hp' v).2
  have fP : (fun v => I.ext.fn "Pq" [v]) = fun v => u.eval v := funext fun v => (hp' v).2
  have m0 : u.natDegree ≠ 0 := by
    intro h0
    have h := hx.2.2
    rw [show I.ext.bind ⟨"rubi1", "Expon"⟩ [fun v => I.ext.fn "Qr" [v]] [] = _ from xQ,
      show I.ext.bind ⟨"rubi1", "Expon"⟩ [fun v => I.ext.fn "Pq" [v]] [] = _ from xP, tP, h0] at h
    have h' : ((Heads.polynomialOfFunction (fun v => I.ext.fn "Qr" [v])).natDegree + 1 : 𝕜) = 0 := by rw [h]; simp
    exact Nat.cast_add_one_ne_zero _ h'
  have l0 : u.coeff u.natDegree ≠ 0 := fun h => m0 (by rw [Polynomial.leadingCoeff_eq_zero.1 h]; simp)
  have hu : ∀ v, HasDerivAt (fun v => I.ext.fn "Pq" [v]) (u.derivative.eval v) v := fun v => fP ▸ u.hasDerivAt v
  have hi := hi t
  simp only [Heads.polynomialDegree, Heads.polynomialCoefficient] at xP xQ cP cQ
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
    have hc := ((hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id _) h1).hasDerivAt.continuousAt.const_mul b).const_add a |>.add
      ((hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id _) h2).hasDerivAt.continuousAt.const_mul c)
    exact ((L.pow.defined_nhds _ _ h1).and ((L.pow.defined_nhds _ _ h2).mono fun _ h => .inr h)).and (hc.eventually (L.pow.defined_nhds _ _ hyt.2.2))
  · generalize I.ext.bind ⟨"rubi1", "Expon"⟩ [fun v => I.ext.fn "Pq" [v]] [] * I.ext.bind _ _ _ = K at hi hK' ⊢
    generalize I.ext.bind ⟨"rubi1", "Coeff"⟩ [fun v => I.ext.fn "Qr" [v]] _ = c' at hi ⊢
    generalize P.pow (_ + _) p = F
    field_simp
    linear_combination -F * hi

theorem rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution.heads rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.identicallyEqual, Heads.derivative], fun E hE =>
    rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution.heads]) _ rfl) (hE Heads.derivative (by simp [rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution.heads]) _ rfl)⟩

theorem rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution.heads rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.identicallyEqual, Heads.derivative], fun E hE =>
    rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution.heads]) _ rfl) (hE Heads.derivative (by simp [rubi01_04_01Rule029PolynomialTimesPowerOfTrinomialInPolynomialSubstitution.heads]) _ rfl)⟩

end OSR.Rubi

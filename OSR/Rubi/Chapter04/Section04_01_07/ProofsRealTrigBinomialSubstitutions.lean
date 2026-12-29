module

public import OSR.Toolkit.TanCarry
import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! # Positive quadratic powers in real trigonometric substitutions

For tangent substitution, `q = 1 + tan(z)^2` is positive. An integer-order
identity for a binomial base therefore lifts to an arbitrary real outer power:
scaling by a positive factor preserves whether the real power is defined.
Multiplying the factors adds their denominator orders, and the Jacobian
adds one more order to the denominator of the written residual integrand.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealTrigCarry

variable {E : HeadInterpretation ℝ} {A B : String → ℝ} {q s t r r' : ℝ} {j : ℤ} {e h e' h' R u : Expr}

local notation "I[" E "]" => FieldInterpretation.real.withHeadInterpretation E
local notation "P[" E "]" => PowerExtension.realWithHeads E

def Value (E : HeadInterpretation ℝ) (B : String → ℝ) (u : Expr) (s : ℝ) : Prop :=
  DefinedWithPowers I[E] P[E] B u ∧ evalWithPowers I[E] P[E] B u = s

theorem Value.variable (B : String → ℝ) (v : String) : Value E B (.var v) (B v) := ⟨trivial, rfl⟩

theorem Value.ofInt (h : HasIntegerValue I[E] P[E] B u j) : Value E B u j := h

theorem Value.add (h : Value E B u s) (k : Value E B R t) : Value E B (.app2 .add u R) (s+t) :=
  ⟨⟨h.1,k.1⟩, by simp only [evalWithPowers,h.2,k.2]⟩

theorem Value.mul (h : Value E B u s) (k : Value E B R t) : Value E B (.app2 .mul u R) (s*t) :=
  ⟨⟨h.1,k.1⟩, by simp only [evalWithPowers,h.2,k.2]⟩

theorem Value.lit (i : ℤ) : Value E B (.int i) (i : ℝ) := ⟨trivial,rfl⟩

theorem Value.half (h : Value E B u s) : Value E B (.app2 .mul u (.pow (.int 2) (.int (-1)))) (s / 2) := by
  refine ⟨⟨h.1,trivial,trivial,.inr (.inl (by norm_num [evalWithPowers]))⟩, ?_⟩
  simp [evalWithPowers, h.2, realWithHeads_pow, Real.rpow_neg_one, div_eq_mul_inv]

/-- The source is the target numerator divided by a real power of a positive quadratic. -/
def Quotient (E : HeadInterpretation ℝ) (A B : String → ℝ) (q r s : ℝ) (e h : Expr) : Prop :=
  DefinedWithPowers I[E] P[E] A e →
    DefinedWithPowers I[E] P[E] B h ∧ evalWithPowers I[E] P[E] A e = r * evalWithPowers I[E] P[E] B h * (q ^ s)⁻¹

theorem Quotient.ofInt (h₁ : EqualValuesUpToPowerQuotient I[E] P[E] A B q r j e h) : Quotient E A B q r j e h :=
  fun hd => by simpa only [Real.rpow_intCast] using h₁ hd

theorem Quotient.pow {p : String} (hq : 0 < q)
    (h₁ : EqualValuesUpToPowerQuotient I[E] P[E] A B q 1 j e h) (hp : B p = A p) :
    Quotient E A B q 1 ((j : ℝ) * B p) (.pow e (.var p)) (.pow h (.var p)) := fun hd => by
  obtain ⟨dh,he⟩ := h₁ hd.1
  simp only [one_mul] at he
  have hs : RealPowerIsDefined (evalWithPowers I[E] P[E] A e) (A p) := by
    rcases hd.2.2 with h | h
    · exact absurd h.1 (by simp [Expr.closed])
    · exact h
  rw [← hp, he, mul_comm] at hs
  obtain ⟨dH,eqH⟩ := hs.const_mul (.inr (inv_pos.2 (zpow_pos hq j)))
  refine ⟨⟨dh,trivial,.inr dH⟩, ?_⟩
  change evalWithPowers I[E] P[E] A e ^ A p = 1 * evalWithPowers I[E] P[E] B h ^ B p * _
  rw [one_mul, ← hp, he, mul_comm _ ((q ^ j)⁻¹), eqH, Real.inv_rpow (zpow_nonneg hq.le j), ← Real.rpow_intCast,
    ← Real.rpow_mul hq.le, mul_comm]

theorem Quotient.mul (hq : 0 < q) (h₁ : Quotient E A B q r s e h) (h₂ : Quotient E A B q r' t e' h') :
    Quotient E A B q (r*r') (s+t) (.app2 .mul e e') (.app2 .mul h h') := fun hd => by
  obtain ⟨d₁,v₁⟩ := h₁ hd.1
  obtain ⟨d₂,v₂⟩ := h₂ hd.2
  refine ⟨⟨d₁,d₂⟩, ?_⟩
  simp only [evalWithPowers,v₁,v₂,Real.rpow_add hq,mul_inv]
  ring

theorem Quotient.mul_left (hq : 0 < q) (h₁ : DefinedWithPowers I[E] P[E] A e → evalWithPowers I[E] P[E] A e = (q ^ j)⁻¹)
    (h₂ : Quotient E A B q r t e' h') : Quotient E A B q r ((j : ℝ)+t) (.app2 .mul e e') h' := fun hd => by
  obtain ⟨dh,vh⟩ := h₂ hd.2
  refine ⟨dh, ?_⟩
  simp only [evalWithPowers,h₁ hd.1,vh,Real.rpow_add hq,Real.rpow_intCast,mul_inv]
  ring

theorem Quotient.div (hq : 0 < q) (hQ : Value E B R q) (h₁ : Quotient E A B q r s e h)
    (hu : Value E B u t) (ht : t = s + 1) :
    EqualValuesUpToFactor I[E] P[E] (r*q) A B e (.app2 .mul h (.pow (.pow R u) (.int (-1)))) := fun hd => by
  obtain ⟨dh,vh⟩ := h₁ hd
  have audit : evalWithPowers I[E] P[E] B (.pow R u) = q ^ t := by
    simp only [evalWithPowers,hQ.2,hu.2,realWithHeads_pow]
  refine ⟨⟨dh,⟨hQ.1,hu.1,.inr ?_⟩,trivial,.inl ⟨rfl,-1,by simp [evalWithPowers],fun _ => audit ▸ (Real.rpow_pos_of_pos hq t).ne'⟩⟩, ?_⟩
  · rw [hQ.2,hu.2,pow_defined_iff_real]
    exact .inl hq
  · rw [vh,show evalWithPowers I[E] P[E] B (.app2 .mul h (.pow (.pow R u) (.int (-1)))) =
        evalWithPowers I[E] P[E] B h * P[E].pow (evalWithPowers I[E] P[E] B (.pow R u)) (-1) by norm_num [evalWithPowers],
        audit,realWithHeads_pow,Real.rpow_neg_one,ht,Real.rpow_add hq,Real.rpow_one]
    field_simp [hq.ne', (Real.rpow_pos_of_pos hq s).ne']

end RealTrigCarry

end OSR.Rubi

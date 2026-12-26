module

public import OSR.FractionalPower.Toolkit
public import OSR.HeadSemantics
public import OSR.Toolkit.GeometricDivision

@[expose] public section

/-! # Explicit Laurent quotient and remainder of a monomial over a binomial -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

noncomputable def monomialDivisionMeaning {K : Type} [Field K]
    (f : K → K → K → ℤ → ℕ → K) : HeadMeaning K :=
  .point (fun vs => match vs with
    | [x, a, b, m, d] => f x a b ((intValue? m).getD 0) ((intValue? d).getD 0).toNat
    | _ => 0)
    (fun vs => match vs with
    | [x, a, b, m, d] => ∃ M : ℤ, ∃ D : ℕ, (M : K) = m ∧ (D : K) = d ∧ b ≠ 0 ∧
        (M < 0 → x ≠ 0 ∧ a ≠ 0)
    | _ => False)

def monomialQuotientSymbol : OpenMathSymbol := ⟨"osr1", "monomial_binomial_quotient"⟩
def monomialRemainderSymbol : OpenMathSymbol := ⟨"osr1", "monomial_binomial_remainder"⟩

/-- The finite Laurent-polynomial quotient of `xᵐ` by `a + b xᵈ`. -/
noncomputable def monomialQuotientHead : HeadSemantics :=
  { sym := monomialQuotientSymbol
    real := some (monomialDivisionMeaning monomialBinomialQuotient)
    complex := some (monomialDivisionMeaning monomialBinomialQuotient) }

/-- The monomial remainder of `xᵐ` after that division. -/
noncomputable def monomialRemainderHead : HeadSemantics :=
  { sym := monomialRemainderSymbol
    real := some (monomialDivisionMeaning monomialBinomialRemainder)
    complex := some (monomialDivisionMeaning monomialBinomialRemainder) }

/-- The Laurent polynomial and the one proper fraction that remains after division. -/
def monomialBinomialExpansion (x a b m : Expr) (d : ℕ) : Expr :=
  let ds : Expr := .int d
  let args := Expr.args [x, a, b, m, ds]
  .app2 .add (.head monomialQuotientSymbol args)
    (.app2 .div (.head monomialRemainderSymbol args) (.app2 .add a (.app2 .mul b (.pow x ds))))

variable {K : Type} [NontriviallyNormedField K] [CharZero K] {I : FieldInterpretation K}
    {P : PowerExtension I} {ρ : String → K}

private theorem read_monomial_division_part {s : OpenMathSymbol} {f : K → K → K → ℤ → ℕ → K}
    (hS : I.ext.GivesMeaning s (monomialDivisionMeaning f)) {x a b m : Expr} {M : ℤ} (d : ℕ)
    (hx : DefinedWithPowers I P ρ x) (ha : DefinedWithPowers I P ρ a) (hb : DefinedWithPowers I P ρ b)
    (hm : DefinedWithPowers I P ρ m) (he : evalWithPowers I P ρ m = M) (hb0 : evalWithPowers I P ρ b ≠ 0)
    (hn : M < 0 → evalWithPowers I P ρ x ≠ 0 ∧ evalWithPowers I P ρ a ≠ 0) :
    let v := Expr.head s (.args [x, a, b, m, .int d])
    DefinedWithPowers I P ρ v ∧
      evalWithPowers I P ρ v = f (evalWithPowers I P ρ x) (evalWithPowers I P ρ a) (evalWithPowers I P ρ b) M d := by
  have hs := hS [evalWithPowers I P ρ x, evalWithPowers I P ρ a, evalWithPowers I P ρ b, evalWithPowers I P ρ m, (d : K)]
  have hargs : evalArgumentsWithPowers I P ρ (.args [x, a, b, m, .int d]) =
      [evalWithPowers I P ρ x, evalWithPowers I P ρ a, evalWithPowers I P ρ b, evalWithPowers I P ρ m, (d : K)] := by
    simp [Expr.args, evalArgumentsWithPowers, evalWithPowers]
  refine ⟨⟨⟨hx, ha, hb, hm, trivial, trivial⟩, ?_⟩, ?_⟩
  · rw [hargs]
    exact hs.2.2 ⟨M, d, he.symm, rfl, hb0, hn⟩
  · change I.ext.head s (evalArgumentsWithPowers I P ρ _) = _
    rw [hargs, hs.1]
    change f _ _ _ ((intValue? (evalWithPowers I P ρ m)).getD 0) ((intValue? (d : K)).getD 0).toNat = _
    rw [he, intValue?_intCast, show (d : K) = ((d : ℤ) : K) by simp, intValue?_intCast]
    rfl

/-- The expression reconstructs `xᵐ/(a + b xᵈ)` on its domain, without changing the weight. -/
theorem read_monomial_binomial_expansion (L : PowerDerivativeLaws I P)
    (hQ : I.ext.GivesMeaning monomialQuotientSymbol (monomialDivisionMeaning monomialBinomialQuotient))
    (hR : I.ext.GivesMeaning monomialRemainderSymbol (monomialDivisionMeaning monomialBinomialRemainder))
    {x a b m : Expr} {M : ℤ} (d : ℕ)
    (hx : DefinedWithPowers I P ρ x) (ha : DefinedWithPowers I P ρ a) (hb : DefinedWithPowers I P ρ b)
    (hm : DefinedWithPowers I P ρ m) (he : evalWithPowers I P ρ m = M)
    (hb0 : evalWithPowers I P ρ b ≠ 0)
    (hn : M < 0 → evalWithPowers I P ρ x ≠ 0 ∧ evalWithPowers I P ρ a ≠ 0)
    (hd : evalWithPowers I P ρ a + evalWithPowers I P ρ b * evalWithPowers I P ρ x ^ d ≠ 0) :
    DefinedWithPowers I P ρ (monomialBinomialExpansion x a b m d) ∧
      evalWithPowers I P ρ (monomialBinomialExpansion x a b m d) =
        evalWithPowers I P ρ x ^ M / (evalWithPowers I P ρ a + evalWithPowers I P ρ b * evalWithPowers I P ρ x ^ d) := by
  obtain ⟨hQd, hQv⟩ := read_monomial_division_part hQ d hx ha hb hm he hb0 hn
  obtain ⟨hRd, hRv⟩ := read_monomial_division_part hR d hx ha hb hm he hb0 hn
  have hp : evalWithPowers I P ρ (.pow x (.int d)) = evalWithPowers I P ρ x ^ d := by
    simp only [evalWithPowers, L.pow_int, zpow_natCast]
  have hpD : DefinedWithPowers I P ρ (.pow x (.int d)) :=
    ⟨hx, trivial, .inl ⟨rfl, d, I.toInt?_cast d, fun ht => absurd ht (Int.natCast_nonneg d).not_gt⟩⟩
  refine ⟨⟨hQd, hRd, ⟨ha, hb, hpD⟩, ?_⟩, ?_⟩
  · change evalWithPowers I P ρ a + evalWithPowers I P ρ b * evalWithPowers I P ρ (.pow x (.int d)) ≠ 0
    rwa [hp]
  · change (evalWithPowers I P ρ _ + evalWithPowers I P ρ _ /
        (evalWithPowers I P ρ a + evalWithPowers I P ρ b * evalWithPowers I P ρ (.pow x (.int d)))) = _
    rw [hQv, hRv, hp]
    exact monomial_binomial_division M d hb0 hd hn

end OSR.Toolkit

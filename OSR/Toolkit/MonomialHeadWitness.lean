module

public import OSR.Heads.Polynomial

@[expose] public noncomputable section

/-! # Monomial witnesses for polynomial heads -/
namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower

/-- Interpret polynomial heads on a sample where each named function is the same monomial. -/
def monomialHeads {K : Type} [Field K] [CharZero K] (n : ℕ) : HeadInterpretation K :=
  { HeadInterpretation.ofList [(⟨"rubi1", "PolyQ"⟩, Heads.isPolynomialMeaning),
      (⟨"rubi1", "Coeff"⟩, Heads.polynomialCoefficientMeaning),
      (⟨"rubi1", "Expon"⟩, Heads.polynomialDegreeMeaning)] with
    fn := fun _ args => args.headD 0 ^ n
    fnDefined := fun _ _ => True }

theorem polynomialOfFunction_monomial {K : Type} [Field K] [Infinite K] (n : ℕ) :
    Heads.polynomialOfFunction (fun v : K => v ^ n) = Polynomial.X ^ n :=
  Heads.polynomialOfFunction_eq fun v => by simp

theorem isPolynomialFunction_monomial {K : Type} [Field K] (n : ℕ) :
    Heads.IsPolynomialFunction (⟨fun v : K => v ^ n, fun _ => True⟩ : PartialFunction K) :=
  ⟨Polynomial.X ^ n, fun _ => by simp⟩

theorem natValue_natCast {K : Type} [Field K] [CharZero K] (n : ℕ) :
    Heads.natValue? (n : K) = some n := by
  classical
  unfold Heads.natValue?
  split
  · rename_i h
    congr 1
    exact_mod_cast h.choose_spec
  · rename_i h
    exact (h ⟨n,rfl⟩).elim

macro "monomial_heads" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, monomialHeads, FieldInterpretation.withHeadInterpretation,
    HeadInterpretation.ofList, lookupMeaning, Heads.isPolynomialMeaning, Heads.polynomialCoefficientMeaning,
    Heads.polynomialDegreeMeaning, polynomialOfFunction_monomial, isPolynomialFunction_monomial,
    show Heads.natValue? (0 : ℝ) = some 0 from by simpa using (natValue_natCast (K := ℝ) 0),
    show Heads.natValue? (1 : ℝ) = some 1 from by simpa using (natValue_natCast (K := ℝ) 1),
    show Heads.natValue? (2 : ℝ) = some 2 from by simpa using (natValue_natCast (K := ℝ) 2),
    show Heads.natValue? (3 : ℝ) = some 3 from by simpa using (natValue_natCast (K := ℝ) 3),
    show Heads.natValue? (0 : ℂ) = some 0 from by simpa using (natValue_natCast (K := ℂ) 0),
    show Heads.natValue? (1 : ℂ) = some 1 from by simpa using (natValue_natCast (K := ℂ) 1),
    show Heads.natValue? (2 : ℂ) = some 2 from by simpa using (natValue_natCast (K := ℂ) 2),
    show Heads.natValue? (3 : ℂ) = some 3 from by simpa using (natValue_natCast (K := ℂ) 3),
    show ∃ k : ℕ, (k : ℝ) = 0 from ⟨0, by norm_num⟩,
    show ∃ k : ℕ, (k : ℝ) = 1 from ⟨1, by norm_num⟩,
    show ∃ k : ℕ, (k : ℝ) = 2 from ⟨2, by norm_num⟩,
    show ∃ k : ℕ, (k : ℝ) = 3 from ⟨3, by norm_num⟩,
    show ∃ k : ℕ, (k : ℝ) = 4 from ⟨4, by norm_num⟩,
    show ∃ k : ℕ, (k : ℂ) = 0 from ⟨0, by norm_num⟩,
    show ∃ k : ℕ, (k : ℂ) = 1 from ⟨1, by norm_num⟩,
    show ∃ k : ℕ, (k : ℂ) = 2 from ⟨2, by norm_num⟩,
    show ∃ k : ℕ, (k : ℂ) = 3 from ⟨3, by norm_num⟩,
    show ∃ k : ℕ, (k : ℂ) = 4 from ⟨4, by norm_num⟩,
    Polynomial.coeff_X_pow, Polynomial.natDegree_X_pow, Expr.args, Function.update,
    evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, eval, evalArguments, List.find?_cons,
    OpenMathSymbol.mk.injEq,
    DefinedSomewhereWithPowers, DefinedSomewhere, Defined, DefinedArguments, intValue?_eq_some_iff])

end OSR.Toolkit

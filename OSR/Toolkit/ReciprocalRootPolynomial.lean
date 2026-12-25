module

public import OSR.FractionalPower.LiteralPowers
public import OSR.Heads.Polynomial
public import OSR.Toolkit.PolynomialReduction
public import OSR.Toolkit.ReciprocalRootSubstitution
public import OSR.Toolkit.RootSubstitution
import OSR.Toolkit.ReciprocalRootSubstitution

@[expose] public section

/-!
# Substitution of `1/(b x)^(1/k)` in a polynomial

RUBI writes `Pq(x)` as `Pq(b⁻¹ y^(-k))` and multiplies by `y^(k q)`, where `q` is the degree of `Pq`, so that the new
integrand has a polynomial in `y`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads

/-- `Denominator[m]`. -/
local notation "den[" m "]" => Expr.head ⟨"rubi1", "Denominator"⟩ (Expr.args [Expr.var m])

/-- `Expon[f(x), x]`. -/
local notation "deg[" f "," x "]" => Expr.bind ⟨"rubi1", "Expon"⟩ x (Expr.args [Expr.fn f (Expr.args [Expr.var x])]) (Expr.args [])

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {env : String → 𝕜} {v w y : 𝕜} {m b : String} {q : ℚ}

/-- `(b x)^m f(x)` for a polynomial `f`, with `y = 1/(b x)^(1/k)`. -/
theorem EqualValuesUpToFactor.reciprocal_root_polynomial (K : PowerDerivativeLaws I P) {f : String}
    (hP : I.ext.GivesMeaning isPolynomial.sym isPolynomialMeaning) (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    (hf : ConditionHoldsWithPowers I P env (.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [.fn f (.args [.var "x"])]) (.args [])))
    (hd : ConditionHoldsWithPowers I P env (.defined deg[f, "x"]))
    (r : IsRootSubstitutionAt I P env "x" (.app2 .mul (.var b) (.var "x")) m q v y w) (hb : env b ≠ 0)
    (hmx : m ≠ "x" := by decide) (hbx : b ≠ "x" := by decide) :
    EqualValuesUpToFactor I P (w * (y ^ 2)⁻¹) (Function.update env "x" v) (Function.update env "x" y⁻¹)
      (.app2 .mul (.pow (.app2 .mul (.var b) (.var "x")) (.var m)) (.fn f (.args [.var "x"])))
      (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul den[m] deg[f, "x"]))
          (.fn f (.args [.app2 .mul (.pow (.var b) (.int (-1))) (.pow (.var "x") (.app2 .mul (.int (-1)) den[m]))])))
        (.pow (.pow (.var "x") (.app2 .add (.app2 .mul den[m] (.app2 .add (.app2 .add (.var m) deg[f, "x"]) (.int 1))) (.int 1)))
          (.int (-1)))) := by
  intro h
  obtain ⟨-, h1⟩ := reciprocal_root K r hmx h.1
  obtain ⟨d1, d2⟩ := r.den y⁻¹
  obtain ⟨N, hN⟩ : ∃ N : ℕ, I.ext.bind ⟨"rubi1", "Expon"⟩ [fun v => I.ext.fn f [v]] [] = (N : 𝕜) := ⟨_, hX.1 _ _⟩
  have h0 := r.ne
  have hi : y⁻¹ ≠ 0 := inv_ne_zero h0
  have hbase := r.base
  have hexp := r.exp
  have hq : (q : 𝕜) * q.den = q.num := by exact_mod_cast congrArg (Rat.cast (K := 𝕜)) (Rat.mul_den_eq_num q)
  have hfd : ∀ v, I.ext.fnDefined f [v] := by
    simp only [ConditionHoldsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, Bool.and_self, eval, evalArguments, Defined, DefinedArguments, Function.update_self, true_and, and_true] at hf
    exact fun v => (((hP _ _).1 hf.2.2).choose_spec v).1
  have hz : ∀ (e : 𝕜) (z : ℤ), e = z → P.powDefined y⁻¹ e ∧ P.pow y⁻¹ e = y⁻¹ ^ z := fun e z he =>
    he ▸ ⟨K.int_defined _ z hi, K.pow_int _ z⟩
  have hv : (env b)⁻¹ * y ^ q.den = v := by
    simp only [evalWithPowers, Function.update_self, Function.update_of_ne hbx] at hbase
    rw [← hbase, inv_mul_cancel_left₀ hb]
  have p0 := hz (q.den * (env m + 1) + 1) (q.num + q.den + 1) (by rw [hexp]; push_cast; linear_combination hq)
  have p1 := hz (q.den * N) (q.den * N) (by push_cast; ring)
  have p2 := hz (-1 * q.den) (-q.den) (by push_cast; ring)
  have p3 := hz (q.den * (env m + N + 1) + 1) (q.den * N + (q.num + q.den + 1))
    (by rw [hexp]; push_cast; linear_combination hq)
  have p4 : y⁻¹ ^ (-(q.den : ℤ)) = y ^ q.den := by rw [inv_zpow, zpow_neg, inv_inv, zpow_natCast]
  have z1 := zpow_ne_zero (q.num + q.den + 1) hi
  have z2 := zpow_ne_zero (q.den * N : ℤ) hi
  have i1 : ∀ u : 𝕜, u ≠ 0 → P.powDefined u (-1) := fun u hu => by simpa using K.int_defined u (-1) hu
  have i2 : ∀ u : 𝕜, P.pow u (-1) = u⁻¹ := K.pow_neg_one
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Function.update_self, Function.update_of_ne hmx, Function.update_of_ne hbx, ne_eq,
    Int.cast_neg, Int.cast_one, true_and, and_true] at hd h h1 d1 d2 ⊢
  simp only [d2, p0.2, i2] at h1
  simp only [hfd] at hd
  simp only [d1, d2, hN, hd.2, hfd, exists_const, p1, p2, p3, p4, i1 _ hb, i2, hv, zpow_add₀ hi (q.den * N : ℤ), i1 _ (mul_ne_zero z2 z1), or_true, true_and, and_true]
  rw [h1]
  field_simp

end OSR.Toolkit

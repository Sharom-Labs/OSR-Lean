module

public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.RubiExtension.Chapter01.Section01_02_02_07.SignedWeight
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.RootQuotient

@[expose] public section

/-! # Written conic reduction for a weighted quartic denominator -/
namespace OSR.RubiExtension.QuarticQuotients.WrittenConic

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

abbrev v := Expr.var
abbrev i := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev sub := Expr.app2 .sub
abbrev inv (u : Expr) := Expr.pow u (i (-1))
abbrev sq (u : Expr) := Expr.pow u (i 2)
abbrev x := v "x"
abbrev binomial (u : Expr) := add (v "d") (mul (v "e") u)
abbrev quarticFactor (pure : Bool) (u : Expr) :=
  add (if pure then v "a" else add (v "a") (mul (v "b") u)) (mul (v "c") (sq u))
abbrev weightPolynomial (u : Expr) := add (add (v "A") (mul (v "B") u)) (mul (v "C") (sq u))
abbrev j := add (v "q") (inv (i 2))
abbrev chartDenominator := sub (i 1) (mul (v "e") (sq x))
abbrev t := mul (mul (v "d") (sq x)) (inv chartDenominator)
abbrev quartic (a b c : String) :=
  add (add (v a) (mul (v b) (sq x))) (mul (v c) (.pow x (i 4)))
abbrev source (pure : Bool) := mul (mul (quartic "A" "B" "C") (.pow (binomial (sq x)) (v "q")))
  (.pow (if pure then add (v "a") (mul (v "c") (.pow x (i 4))) else quartic "a" "b" "c") (i (-2)))
abbrev residual (pure : Bool) := mul (mul (mul (weightPolynomial t) (.pow (binomial t) j)) (inv (sq (quarticFactor pure t)))) (inv chartDenominator)
abbrev chart := mul x (inv (.app2 .root (binomial (sq x)) (i 2)))
abbrev conditions : List Condition := [.ne (v "d") (i 0), .int j]

def build (pure : Bool) : CalculusRule where
  id := if pure then "integration.rubiExtension01_02_02_07WeightedConicPure"
    else "integration.rubiExtension01_02_02_07WeightedConic"
  shape := .antiderivSubst
  x := "x"
  body := source pure
  result := v "I1"
  independent := if pure then ["a","c","d","e","A","B","C","q"] else ["a","b","c","d","e","A","B","C","q"]
  conditions := conditions
  integrals := [("I1", residual pure)]
  substs := [("I1", chart)]
  priority := 100000
  description := "Send the weighted half-order quartic quotient to an ordinary rational integral"
  provenance := ⟨.derived, []⟩

def rubiExtension01_02_02_07WeightedConic : CalculusRule := build false

def rubiExtension01_02_02_07WeightedConicPure : CalculusRule := build true

private theorem holds (L : InterpretationLaws I P) (pure : Bool) :
    SubstitutionHoldsForAllExponents I P "x" conditions (source pure) (v "I1") [("I1",residual pure)] [("I1",chart)] := by
  refine L.substitution_holds_of_integrand_values fun env hc => ?_
  let δ := env "d"
  let ε := env "e"
  let q := env "q"
  let J := q + (2 : K)⁻¹
  let D₀ (u : K) := δ+ε*u
  let T₀ (u : K) := env "a"+(if pure then 0 else env "b")*u+env "c"*u^2
  let Y (u : K) := I.root (D₀ (u^2)) 2
  let Z (u : K) := u*(Y u)⁻¹
  let H₀ (u : K) := 1-ε*u^2
  let U (u : K) := δ*u^2*(H₀ u)⁻¹
  have hd : δ ≠ 0 := by simpa [conditions, AllConditionsHold, ConditionHoldsWithPowers, v, i, exprValue, δ] using hc.1.2.2
  obtain ⟨n,hn⟩ : ∃ n : ℤ, J = n := by
    simpa [conditions, AllConditionsHold, ConditionHoldsWithPowers, j, v, i, add, inv, exprValue, J, q, L.pow.pow_neg_one]
      using hc.2.1.2
  refine ⟨1,Z,fun u => ?_,fun x₀ hF => ?_⟩
  · simp [chart,binomial,x,v,i,add,mul,inv,sq,exprValue,Function.update,L.pow.pow_two,L.pow.pow_neg_one,Z,Y,D₀,δ,ε]
  have h4 (u : K) : u^4 = (u^2)^2 := by ring
  have hSource : ∀ᶠ v in 𝓝 x₀, P.powDefined (D₀ (v^2)) q ∧ T₀ (v^2) ≠ 0 := by
    filter_upwards [hF] with u hu
    cases pure <;> simpa [source,quartic,binomial,quarticFactor,weightPolynomial,x,v,i,add,mul,inv,sq,TermIsDefined,exprValue,Expr.closed,Function.update,
      L.pow.pow_two,L.pow_two_defined,L.pow_neg_one_defined,D₀,T₀,δ,ε,q,h4] using hu
  have hh : ∀ᶠ u in 𝓝 x₀, HasStrictDerivAt (fun v => D₀ (v^2)) (2*ε*u) u ∧
      I.rootDefined (D₀ (u^2)) 2 ∧ D₀ (u^2) ≠ 0 := hSource.mono fun u hu => by
    refine ⟨?_,L.root_of_half _ _ n hu.1 hn,L.pow.ne_zero _ _ hu.1⟩
    refine (((hasStrictDerivAt_id u).fun_pow 2).const_mul ε).const_add δ |>.congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    ring
  obtain ⟨hY,hSq,hY'⟩ := (L.eventually_hasStrictDerivAt_root_comp hh).self_of_nhds
  change Y x₀ ≠ 0 at hY
  change Y x₀^2 = δ + ε*x₀^2 at hSq
  have hRoot := hh.self_of_nhds.2.1
  obtain ⟨hH,hU⟩ := conic_parameter_sq hd hY hSq
  have hH' : H₀ (Z x₀) = δ / Y x₀^2 := by simpa only [H₀,Z,div_eq_mul_inv] using hH
  have hHnz := hH'.symm ▸ div_ne_zero hd (pow_ne_zero 2 hY)
  have hU' : U (Z x₀) = x₀^2 := by simpa only [U,H₀,Z,div_eq_mul_inv] using hU
  have hZ : HasStrictDerivAt Z (H₀ (Z x₀)/Y x₀) x₀ := by
    have hz := (hasStrictDerivAt_id x₀).fun_div hY' hY
    change HasStrictDerivAt _ ((1*Y x₀ - x₀*(2*ε*x₀*(2*Y x₀)⁻¹))/Y x₀^2) x₀ at hz
    refine (by simpa only [Z, Pi.div_def, id_eq, div_eq_mul_inv] using hz : HasStrictDerivAt Z _ x₀).congr_deriv ?_
    rw [hH']
    field_simp [hY]
    linear_combination hSq
  have hJ : P.powDefined (D₀ (x₀^2)) J := by rw [hn]; exact L.pow.int_defined _ n hh.self_of_nhds.2.2
  have hPow : P.pow (D₀ (x₀^2)) q = P.pow (D₀ (x₀^2)) J / Y x₀ := by
    have hq : q = (2 : K)⁻¹ + ((n-1 : ℤ) : K) := by
      push_cast
      have h2 : (2 : K)⁻¹ + 2⁻¹ = 1 := by field_simp; norm_num
      linear_combination hn - h2
    have h := weighted_conic L x₀ (D₀ (x₀^2)) 1 (fun _ => 1) 0 n
      (by rw [← hq]; exact hSource.self_of_nhds.1)
    rw [← hq] at h
    rw [hn,L.pow.pow_int]
    apply (eq_div_iff hY).mpr
    simpa only [weight, mul_zero, zpow_zero, one_mul, one_pow, div_one, mul_one] using h
  refine ⟨H₀ (Z x₀)/Y x₀, ?_, hZ, div_ne_zero hHnz hY, ?_, ?_,fun _ => by simp [v,TermIsDefined,exprValue]⟩
  · simpa [chart,binomial,x,v,i,add,mul,inv,sq,TermIsDefined,exprValue,Expr.closed,Function.update,
      L.pow.pow_two,L.pow_two_defined,L.pow_neg_one_defined,D₀,Y,δ,ε,hY] using hRoot
  · have hd'' : H₀ (Z x₀) ≠ 0 := hHnz
    have hT' : T₀ (U (Z x₀)) ≠ 0 := by rw [hU']; exact hSource.self_of_nhds.2
    have hN' : P.powDefined (D₀ (U (Z x₀))) J := by rwa [hU']
    cases pure <;> simp only [residual, weightPolynomial, quarticFactor, binomial, t, chartDenominator, j, x, v, i, add, sub, mul, inv, sq,
      Bool.false_eq_true, ite_eq_right, ite_eq_left, not_false_eq_true]
    all_goals
      simp only [TermIsDefined, exprValue, Expr.closed, Function.update, L.pow.pow_two, L.pow_two_defined,
        L.pow_neg_one_defined, L.pow.pow_neg_one, dite_eq_left, dite_eq_right, not_false_eq_true, true_and,
        and_true, String.reduceEq]
      norm_num [zpow_neg, pow_ne_zero, H₀, U, D₀, T₀, J, δ, ε, q] at hd'' hT' hN' ⊢
      repeat' first | assumption | constructor
  · let W₀ (v : K) := env "A" + env "B"*v + env "C"*v^2
    have heq : W₀ (x₀^2)*P.pow (D₀ (x₀^2)) q*(T₀ (x₀^2)^2)⁻¹ =
      (W₀ (U (Z x₀))*P.pow (D₀ (U (Z x₀))) J * (T₀ (U (Z x₀))^2)⁻¹*(H₀ (Z x₀))⁻¹) *
        (H₀ (Z x₀)/Y x₀) := by
      rw [hU',hPow]
      field_simp
    cases pure <;> simp only [source,quartic,residual,weightPolynomial,quarticFactor,t,chartDenominator,j,x,v,i,add,sub,mul,inv,sq,binomial,
      Bool.false_eq_true, ite_eq_right, ite_eq_left, not_false_eq_true]
    all_goals
      simp only [exprValue,Function.update,L.pow.pow_two,L.pow.pow_neg_one,dite_eq_left,dite_eq_right,
        not_false_eq_true,String.reduceEq,one_mul]
      norm_num [zpow_neg, W₀, H₀, U, D₀, T₀, J, δ, ε, q, h4] at heq ⊢
      exact heq

theorem rubiExtension01_02_02_07WeightedConic_holds_real :
    rubiExtension01_02_02_07WeightedConic.HoldsForAllExponents .real := holds InterpretationLaws.real false

theorem rubiExtension01_02_02_07WeightedConic_holds_complex :
    rubiExtension01_02_02_07WeightedConic.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (holds InterpretationLaws.complex false)

theorem rubiExtension01_02_02_07WeightedConicPure_holds_real :
    rubiExtension01_02_02_07WeightedConicPure.HoldsForAllExponents .real := holds InterpretationLaws.real true

theorem rubiExtension01_02_02_07WeightedConicPure_holds_complex :
    rubiExtension01_02_02_07WeightedConicPure.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (holds InterpretationLaws.complex true)

end OSR.RubiExtension.QuarticQuotients.WrittenConic

module

public import OSR.Heads.Hypergeometric2F1
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.QuadraticRootQuotient
import OSR.Toolkit.ReciprocalAffineHypergeometric

@[expose] public section
noncomputable section

/-! # Reciprocal affine chart for Rubi's linear times quadratic powers -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Variable names in a Rubi rule for `(d+ex)^m(a+bx+cx²)^p`;
`none` in the linear coefficient removes the linear term of the quadratic. -/
structure ReciprocalAffineNames where
  aName : String
  bName : Option String
  cName : String
  dName : String
  eName : String
  mName : String

namespace ReciprocalAffineNames

local infixl:65 " +ₑ " => Expr.app2 BinaryOperation.add
local infixl:65 " -ₑ " => Expr.app2 BinaryOperation.sub
local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul
local infixl:70 " /ₑ " => Expr.app2 BinaryOperation.div
local notation "-ₑ" e => Expr.app1 UnaryOperation.neg e
local notation e "²ₑ" => Expr.pow e (Expr.int 2)

def a (s : ReciprocalAffineNames) : Expr := .var s.aName
def b (s : ReciprocalAffineNames) : Expr := s.bName.elim ((Expr.int 0)) Expr.var
def c (s : ReciprocalAffineNames) : Expr := .var s.cName
def d (s : ReciprocalAffineNames) : Expr := .var s.dName
def e (s : ReciprocalAffineNames) : Expr := .var s.eName
def m (s : ReciprocalAffineNames) : Expr := .var s.mName

def linear (s : ReciprocalAffineNames) : Expr := s.d +ₑ s.e *ₑ .var "x"
def quadratic (s : ReciprocalAffineNames) : Expr :=
  (s.bName.elim s.a fun b => s.a +ₑ .var b *ₑ .var "x") +ₑ s.c *ₑ (Expr.var "x")²ₑ

def body (s : ReciprocalAffineNames) : Expr :=
  .pow s.linear s.m *ₑ .pow s.quadratic (.var "p")

def resultant (s : ReciprocalAffineNames) : Expr := s.e²ₑ *ₑ s.a -ₑ s.e *ₑ s.b *ₑ s.d +ₑ s.c *ₑ s.d²ₑ
def linearTerm (s : ReciprocalAffineNames) : Expr := s.b *ₑ s.e -ₑ (Expr.int 2) *ₑ s.c *ₑ s.d
def centralValue (s : ReciprocalAffineNames) : Expr := s.c -ₑ s.linearTerm²ₑ /ₑ ((Expr.int 4) *ₑ s.resultant)
def centered (s : ReciprocalAffineNames) : Expr := (Expr.int 1) /ₑ s.linear +ₑ s.linearTerm /ₑ ((Expr.int 2) *ₑ s.resultant)
def argument (s : ReciprocalAffineNames) : Expr := (-ₑ s.resultant) *ₑ s.centered²ₑ /ₑ s.centralValue
def cut (s : ReciprocalAffineNames) : Expr := (Expr.int 1) -ₑ s.argument

def result (s : ReciprocalAffineNames) : Expr :=
  (s.centered *ₑ .pow s.linear (s.m +ₑ (Expr.int 2)) *ₑ .pow s.quadratic (.var "p") *ₑ
    .pow s.cut (-ₑ (.var "p")) *ₑ .head ⟨"rubi1", "Hypergeometric2F1"⟩
      (.args [(Expr.int 1) /ₑ (Expr.int 2), -ₑ (.var "p"), (Expr.int 3) /ₑ (Expr.int 2), s.argument])) /ₑ (-ₑ s.e)

def powerRelation (s : ReciprocalAffineNames) : Condition := .eq (s.m +ₑ (Expr.int 2) *ₑ .var "p" +ₑ (Expr.int 2)) ((Expr.int 0))

def chart (s : ReciprocalAffineNames) (r : CalculusRule) (terminating : Bool := false) : CalculusRule :=
  { r with id := r.id ++ (if terminating then "ReciprocalAffineTerminatingComplexForm" else "ReciprocalAffineComplexForm")
           result := s.result
           conditions := (r.conditions ++ [.ne s.resultant (Expr.int 0), .ne s.centralValue (Expr.int 0)]) ++
             (if terminating then [.int (.var "p"), .gt (.var "p") (.int 0)] else [])
           offCutComplex := if terminating then [] else [s.cut] }

end ReciprocalAffineNames

local notation "I[" E "]" => FieldInterpretation.complex.withHeadInterpretation E
local notation "P[" E "]" => PowerExtension.complexWithHeads E
local notation "𝑣[" E "," u "]" => evalWithPowers (I[E]) (P[E]) u
local notation "𝒟[" E "," u "]" => DefinedWithPowers (I[E]) (P[E]) u
local notation "𝒞[" E "," u "]" => ConditionHoldsWithPowers (I[E]) (P[E]) u

private theorem complex_expr_pow {E : HeadInterpretation ℂ} (a b : ℂ) : (P[E]).pow a b = a^b := rfl

private theorem reciprocal_affine_half_not_pole : ¬IsNonpositiveInteger (1/2 : ℂ) := by
  rintro ⟨n, hn⟩
  exact one_half_ne_int (-((n : ℕ) : ℤ)) (by push_cast; exact hn)

/-- An expression-level certificate shared by the quadratic and binomial rules. -/
theorem ReciprocalAffineNames.holds_complex (s : ReciprocalAffineNames) (r : CalculusRule)
    (hx : r.x = "x") (hshape : r.shape = .antideriv) (hExcluded : r.excluded = []) (hb : r.body = s.body)
    (hnames : s.aName ≠ "x" ∧ (∀ b ∈ s.bName, b ≠ "x") ∧ s.cName ≠ "x" ∧
      s.dName ≠ "x" ∧ s.eName ≠ "x" ∧ s.mName ≠ "x")
    (heMem : .ne s.e (.int 0) ∈ r.conditions) (hmMem : s.powerRelation ∈ r.conditions) (terminating : Bool := false) :
    CalculusRule.HoldsForAllExponentsWithHeads [Heads.hypergeometric2F1] (s.chart r terminating) .complex := by
  obtain ⟨haX, hbX, hcX, hdX, heX, hmX⟩ := hnames
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => ?_⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  have F := Hypergeometric2F1DerivativeLaws.complex (by simp) hE
  let a (env : String → ℂ) := env s.aName
  let b (env : String → ℂ) := s.bName.elim 0 env
  let c (env : String → ℂ) := env s.cName
  let d (env : String → ℂ) := env s.dName
  let e (env : String → ℂ) := env s.eName
  let m (env : String → ℂ) := env s.mName
  let L (env : String → ℂ) (v : ℂ) := d env + e env * v
  let Q (env : String → ℂ) (v : ℂ) := a env + b env * v + c env * v^2
  let A (env : String → ℂ) := e env^2 * a env - e env * b env * d env + c env * d env^2
  let J (env : String → ℂ) := b env * e env - 2 * c env * d env
  let H (env : String → ℂ) := c env - J env^2 / (4*A env)
  let Y (env : String → ℂ) (v : ℂ) := (L env v)⁻¹ + J env / (2*A env)
  let z (env : String → ℂ) (v : ℂ) := -A env * (Y env v)^2 / H env
  have bval (env : String → ℂ) : 𝑣[E, env] s.b = b env := by
    cases h : s.bName <;> simp [ReciprocalAffineNames.b, b, h, evalWithPowers]
  have bu (env : String → ℂ) (v : ℂ) : b (Function.update env "x" v) = b env := by
    cases h : s.bName with
    | none => simp [b, h]
    | some n => simp [b, h, hbX n (by simp [h])]
  have coeff (env : String → ℂ) (hc : ∀ cond ∈ (s.chart r terminating).conditions, 𝒞[E, env] cond) :
      e env ≠ 0 ∧ m env + 2 * env "p" + 2 = 0 ∧ A env ≠ 0 ∧ H env ≠ 0 := by
    have he := hc _ (List.mem_append_left _ (List.mem_append_left _ heMem))
    have hm := hc _ (List.mem_append_left _ (List.mem_append_left _ hmMem))
    have hA := hc (.ne s.resultant (.int 0)) (List.mem_append_left _ (List.mem_append_right _ (by simp)))
    have hH := hc (.ne s.centralValue (.int 0)) (List.mem_append_left _ (List.mem_append_right _ (by simp)))
    simp [ReciprocalAffineNames.powerRelation, ReciprocalAffineNames.m, ReciprocalAffineNames.e,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, e, m] at he hm
    refine ⟨he, ?_, ?_, ?_⟩
    · exact hm
    · simpa only [ReciprocalAffineNames.resultant, ReciprocalAffineNames.a, ReciprocalAffineNames.c,
        ReciprocalAffineNames.d, ReciprocalAffineNames.e, evalWithPowers, K.pow_two, bval, A, a,c,d,e,
        Int.cast_ofNat, Int.cast_zero] using hA.2.2
    · simpa only [ReciprocalAffineNames.centralValue, ReciprocalAffineNames.resultant, ReciprocalAffineNames.linearTerm,
        ReciprocalAffineNames.a, ReciprocalAffineNames.c, ReciprocalAffineNames.d, ReciprocalAffineNames.e,
        evalWithPowers, K.pow_two, bval, A,J,H,a,c,d,e,Int.cast_ofNat,Int.cast_zero] using hH.2.2
  have lval (env : String → ℂ) (v : ℂ) : 𝑣[E, Function.update env "x" v] s.linear = L env v := by
    simp [ReciprocalAffineNames.linear, ReciprocalAffineNames.d, ReciprocalAffineNames.e, d, e, L,
      evalWithPowers, hdX, heX]
  have qval (env : String → ℂ) (v : ℂ) : 𝑣[E, Function.update env "x" v] s.quadratic = Q env v := by
    cases h : s.bName with
    | none => simp [ReciprocalAffineNames.quadratic, ReciprocalAffineNames.a, ReciprocalAffineNames.c,
        a,c,b,Q,h,evalWithPowers,K.pow_two,haX,hcX]
    | some n => simp [ReciprocalAffineNames.quadratic, ReciprocalAffineNames.a, ReciprocalAffineNames.c,
        a,c,b,Q,h,evalWithPowers,K.pow_two,haX,hcX,hbX n (by simp [h])]
  have cutval (env : String → ℂ) (v : ℂ) : 𝑣[E, Function.update env "x" v] s.cut = 1-z env v := by
    simp [ReciprocalAffineNames.cut, ReciprocalAffineNames.argument, ReciprocalAffineNames.centralValue,
      ReciprocalAffineNames.centered, ReciprocalAffineNames.resultant, ReciprocalAffineNames.linearTerm,
      ReciprocalAffineNames.a, ReciprocalAffineNames.c, ReciprocalAffineNames.d, ReciprocalAffineNames.e,
      evalWithPowers, K.pow_two, bval, bu, lval, A, J, H, Y, z, a,c,d,e,haX,hcX,hdX,heX,
      one_div]
  have defined_b (env : String → ℂ) : 𝒟[E, env] s.b := by
    cases h : s.bName <;> simp [ReciprocalAffineNames.b, h, DefinedWithPowers]
  have defined_q (env : String → ℂ) : 𝒟[E, env] s.quadratic := by
    cases h : s.bName <;> simp [ReciprocalAffineNames.quadratic, ReciprocalAffineNames.a, ReciprocalAffineNames.c,
      h, DefinedWithPowers, evalWithPowers, toInt_two]
  have bodydom (env : String → ℂ) (v : ℂ) : 𝒟[E, Function.update env "x" v] s.body ↔
      (P[E]).powDefined (L env v) (m env) ∧ (P[E]).powDefined (Q env v) (env "p") := by
    simp [ReciprocalAffineNames.body, ReciprocalAffineNames.linear, ReciprocalAffineNames.m, ReciprocalAffineNames.d,
      ReciprocalAffineNames.e, DefinedWithPowers, evalWithPowers, defined_q, qval, m, d, e, L, hdX,
      heX, hmX, show "p" ≠ "x" by decide]
  have cutdom (env : String → ℂ) (v : ℂ) (hl : L env v ≠ 0) (hA : A env ≠ 0) (hH : H env ≠ 0) :
      𝒟[E, Function.update env "x" v] s.cut := by
    simp [ReciprocalAffineNames.cut, ReciprocalAffineNames.argument, ReciprocalAffineNames.centralValue,
      ReciprocalAffineNames.centered, ReciprocalAffineNames.resultant, ReciprocalAffineNames.linearTerm,
      ReciprocalAffineNames.a, ReciprocalAffineNames.c, ReciprocalAffineNames.d, ReciprocalAffineNames.e,
      ReciprocalAffineNames.linear, DefinedWithPowers, evalWithPowers, K.pow_two, defined_b, bval, bu,
      toInt_two, haX,hcX,hdX,heX,
      show d env + e env * v ≠ 0 from hl, show e env^2 * a env - e env*b env*d env + c env*d env^2 ≠ 0 from hA,
      show c env - J env^2/(4*A env) ≠ 0 from hH, A, H, J, a,c,d,e]
  have thin : BranchCutsAreThin (I[E]) (P[E]) (s.chart r terminating).x
      (s.chart r terminating).conditions (s.chart r terminating).body [s.cut] := by
    intro env hc t ht
    rw [show (s.chart r terminating).x = "x" from hx, show (s.chart r terminating).body = s.body from hb] at *
    obtain ⟨he, _, hA, hH⟩ := coeff env hc
    have hl : ∀ᶠ v in 𝓝 t, L env v ≠ 0 := ht.mono fun v hv => K.ne_zero _ _ ((bodydom env v).1 hv).1
    have hfreq := frequently_reciprocal_affine_cut (s := J env / (2*A env)) he hA hH hl.self_of_nhds
    apply (hfreq.and_eventually ((eventually_eventually_nhds.2 ht).and (eventually_eventually_nhds.2 hl))).mono
    rintro v ⟨hv, hFv, hlv⟩
    have dc := (((hasDerivAt_reciprocal_affine_shift (s := J env / (2*A env)) hlv.self_of_nhds).pow 2).const_mul (-A env)).div_const (H env)
    have hcut : ∀ᶠ w in 𝓝 v, 1-z env w ∈ Complex.slitPlane :=
      (dc.const_sub 1).continuousAt (Complex.isOpen_slitPlane.mem_nhds hv)
    filter_upwards [hFv, hlv, hcut] with w hF hw hB
    exact (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2
      ⟨hF, fun u hu => by obtain rfl := List.mem_singleton.1 hu; exact ⟨cutdom env w hw hA hH, cutval env w ▸ hB⟩⟩
  have mainProof (env : String → ℂ) (hc : ∀ cond ∈ (s.chart r terminating).conditions, 𝒞[E, env] cond) (t : ℂ)
      (near : ∀ᶠ v in 𝓝 t, (P[E]).powDefined (L env v) (m env) ∧
        (P[E]).powDefined (Q env v) (env "p") ∧ (1-z env v ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-(env "p")))) :
      (∀ᶠ v in 𝓝 t, 𝒟[E, Function.update env "x" v] s.result) ∧
      HasDerivAt (fun v => 𝑣[E, Function.update env "x" v] s.result) (L env t ^ m env * Q env t ^ env "p") t := by
    obtain ⟨he, hm, hA, hH⟩ := coeff env hc
    have hl : ∀ᶠ v in 𝓝 t, L env v ≠ 0 := near.mono fun v hv => K.ne_zero _ _ hv.1
    have dL : HasDerivAt (L env) (e env) t := by simpa [L] using
      ((hasDerivAt_id' t).const_mul (e env)).const_add (d env)
    have dQ := hasDerivAt_quadratic_polynomial (a env) (b env) (c env) t
    have dY : HasDerivAt (Y env) (-(e env) / L env t ^ 2) t :=
      hasDerivAt_reciprocal_affine_shift hl.self_of_nhds
    have hW (v : ℂ) (hv : L env v ≠ 0) : A env * (Y env v)^2 + H env = (e env)^2 * Q env v / L env v^2 :=
      reciprocal_affine_complete_square hA hv rfl rfl rfl
    have main := hasDerivAt_reciprocal_affine_hypergeometric2F1 he hH hm dL dQ dY (hl.mono hW)
      near.self_of_nhds.1 near.self_of_nhds.2.1 near.self_of_nhds.2.2
    have argval (v : ℂ) : 𝑣[E, Function.update env "x" v] s.argument = z env v := by
      have h := cutval env v
      simp only [ReciprocalAffineNames.cut, evalWithPowers, Int.cast_one] at h
      exact sub_right_injective h
    have yval (v : ℂ) : 𝑣[E, Function.update env "x" v] s.centered = Y env v := by
      simp [ReciprocalAffineNames.centered, ReciprocalAffineNames.resultant, ReciprocalAffineNames.linearTerm,
        ReciprocalAffineNames.a, ReciprocalAffineNames.c, ReciprocalAffineNames.d, ReciprocalAffineNames.e,
        evalWithPowers, K.pow_two, bval, bu, lval, A, J, Y, a,c,d,e,haX,hcX,hdX,heX,one_div]
    have pX : "p" ≠ "x" := by decide
    refine ⟨?_, main.congr_of_eventuallyEq ?_⟩
    · filter_upwards [near,hl] with v ⟨hLv,hQv,hBv⟩ hlv
      have hL₂ := K.defined_of_eq_add_int (q := m env + 2) 2 hLv (by norm_num)
      have hB0 : 1-z env v ≠ 0 := by
        have ev : 1-z env v = (A env * Y env v ^ 2 + H env) / H env := by
          dsimp only [z]; field_simp; ring
        rw [ev, hW v hlv]
        exact div_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero _ he) (K.ne_zero _ _ hQv))
          (pow_ne_zero _ hlv)) hH
      have hBP : (P[E]).powDefined (1-z env v) (-(env "p")) := by
        rcases hBv with h | ⟨n, hn⟩
        · exact Or.inl h
        · exact Or.inr ⟨hB0, -(n : ℤ), by push_cast; exact hn⟩
      have hhead : Hypergeometric2F1Domain (fun z => 1-z ∈ Complex.slitPlane) (2 : ℂ)⁻¹
          (-(env "p")) (3/2) (z env v) :=
        Or.inr ⟨by ring, by simpa only [one_div] using reciprocal_affine_half_not_pole, hBv⟩
      have hparts := cutdom env v hlv hA hH
      change True ∧ 𝒟[E, Function.update env "x" v] s.argument at hparts
      have hy : 𝒟[E, Function.update env "x" v] s.centered := hparts.2.1.2.1
      have hlin : 𝒟[E, Function.update env "x" v] s.linear := by
        simp [ReciprocalAffineNames.linear, ReciprocalAffineNames.d, ReciprocalAffineNames.e, DefinedWithPowers]
      change 𝒟[E, Function.update env "x" v] s.result
      simp [ReciprocalAffineNames.result, ReciprocalAffineNames.m, ReciprocalAffineNames.e,
        DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
        m,e,hmX,heX,pX,hy,hlin,defined_q,lval,qval,cutval,argval,hparts.2,cutdom env v hlv hA hH,
        hL₂,hQv,hBP,F.dom,hhead,he]
    · apply Eventually.of_forall
      intro v
      simp [ReciprocalAffineNames.result, ReciprocalAffineNames.m, ReciprocalAffineNames.e,
        evalWithPowers, evalArgumentsWithPowers, complex_expr_pow, lval, qval, cutval, argval, yval,
        F.head, m,e,hmX,heX,pX,z,Q]

  have evalBody (env : String → ℂ) (v : ℂ) :
      𝑣[E, Function.update env "x" v] s.body = L env v ^ m env * Q env v ^ env "p" := by
    simp [ReciprocalAffineNames.body, ReciprocalAffineNames.m,
      evalWithPowers, complex_expr_pow, lval, qval, m, hmX, show "p" ≠ "x" by decide]
  cases terminating with
  | false =>
    refine ⟨thin, ?_⟩
    simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers,
      CalculusRule.awayFromBranchCuts, ReciprocalAffineNames.chart, hx, hshape, hExcluded, hb]
    intro env hc t ht
    have near : ∀ᶠ v in 𝓝 t, (P[E]).powDefined (L env v) (m env) ∧
        (P[E]).powDefined (Q env v) (env "p") ∧ (1-z env v ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-(env "p"))) := by
      filter_upwards [ht] with v hv
      obtain ⟨hbv, hcut⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv
      obtain ⟨hLv, hQv⟩ := (bodydom env v).1 hbv
      exact ⟨hLv, hQv, .inl (cutval env v ▸ (hcut _ List.mem_cons_self).2)⟩
    rw [evalWithPowers_undefinedOnBranchCutsOf, evalBody]
    exact mainProof env hc t near
  | true =>
    simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
      CalculusRule.HoldsForIntegrandWithPowers, ReciprocalAffineNames.chart, hx, hshape, hExcluded, hb, ite_true]
    intro env hc t ht
    have hpI := hc (.int (.var "p")) (List.mem_append_right _ (by simp))
    obtain ⟨-, n, hn⟩ := hpI
    have ep : env "p" = n := (intValue?_eq_some_iff _ _).1 hn
    have hpPos := hc (.gt (.var "p") (.int 0)) (List.mem_append_right _ (by simp))
    have hn0 : 0 ≤ n := by
      have h : (0 : ℝ) < n := by
        simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, ep,
          FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation] using hpPos
      exact_mod_cast h.le
    have hp : IsNonpositiveInteger (-(env "p")) := by
      refine ⟨n.toNat, ?_⟩
      rw [ep]
      exact_mod_cast congrArg Neg.neg (Int.toNat_of_nonneg hn0).symm
    have near : ∀ᶠ v in 𝓝 t, (P[E]).powDefined (L env v) (m env) ∧
        (P[E]).powDefined (Q env v) (env "p") ∧ (1-z env v ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-(env "p"))) :=
      ht.mono fun v hv =>
        let h := (bodydom env v).1 hv
        ⟨h.1, h.2, Or.inr hp⟩
    rw [evalBody]
    exact mainProof env hc t near

end OSR.Toolkit

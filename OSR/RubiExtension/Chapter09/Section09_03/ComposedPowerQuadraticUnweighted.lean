module

public import OSR.RubiExtension.Chapter09.Section09_03.ComposedPowerQuadratic

@[expose] public section

/-! The signed conic substitution without a power of the variable. -/

namespace OSR.RubiExtension.ComposedPowers

open OSR OSR.FractionalPower OSR.Toolkit

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

noncomputable def conicUnweighted (P : PowerExtension I) (B C D r p y : K) : K :=
  (r+B*y^2) * P.pow (C+D*r+D*B*y^2) p / I.root (2*r+B*y^2) 2

/-- The rule for `(c+d √(a+b x²))^p` itself. It holds at `x = 0` too, and for `b = 0`. -/
def SignedConicUnweightedStatement (P : PowerExtension I) : Prop :=
  ∀ (A B C D r p t : K) (G : K → K),
    r^2 = A → I.rootDefined (A+B*t^2) 2 → A+B*t^2 ≠ 0 →
    let u := conicU I A B t
    I.rootDefined (u+r) 2 → u+r ≠ 0 → P.powDefined (C+D*u) p →
    HasDerivAt G (conicUnweighted P B C D r p (conicY I A B r t)) (conicY I A B r t) →
    HasDerivAt (fun x => 2 * G (conicY I A B r x)) (P.pow (C+D*u) p) t

private theorem signed_conic_unweighted (L : InterpretationLaws I P) (Q : SquareRootLaws I) :
    SignedConicUnweightedStatement P := by
  intro A B C D r p t G hr ha ha0 u hb hb0 _ hG
  obtain ⟨hh0, hH, hu, -, hd⟩ := signed_coordinate L Q hr ha ha0 hb hb0
  have hu0 : u ≠ 0 := fun e => ha0 (by
    have hs : u^2 = A+B*t^2 := Q.sq _ ha
    simpa [e] using hs.symm)
  have hH' : 2*r+B*(conicY I A B r t)^2 = u+r := hH.symm.trans (Q.sq _ hb)
  have hv : C+D*r+D*B*(conicY I A B r t)^2 = C+D*u := by linear_combination -D*hu
  refine ((hG.comp t hd).const_mul 2).congr_deriv ?_
  rw [conicUnweighted, hv, hH', ← hu]
  change I.root (u+r) 2 ≠ 0 at hh0
  change 2 * (u * P.pow (C+D*u) p / I.root (u+r) 2 * (I.root (u+r) 2 / (2*u))) = _
  field_simp

theorem signed_conic_unweighted_holds_real : SignedConicUnweightedStatement PowerExtension.real :=
  signed_conic_unweighted InterpretationLaws.real (SquareRootLaws.real .none)

theorem signed_conic_unweighted_holds_complex : SignedConicUnweightedStatement PowerExtension.complex :=
  signed_conic_unweighted InterpretationLaws.complex (SquareRootLaws.complex .none)

end OSR.RubiExtension.ComposedPowers

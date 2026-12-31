(* Extends 8 Special functions/8.8 Polylogarithm function.m.
   These proposed rules are not part of released Rubi. They stand after its last rule,
   so that linear arguments and exact derivatives of the argument go first.

   Integration by parts for the dilogarithm of a rational function was proposed by Ben Ruijl,
   https://github.com/RuleBasedIntegration/Rubi/issues/63.

   d/dx PolyLog[2,u] = -Log[1-u]*D[u,x]/u. The condition leaves out the cut u >= 1 of the
   dilogarithm, and the zeros of u, where the written quotient Log[1-u]/u has no value. The gap
   is removable (the limit is -1), and the proofs include these points with that limit. The bound
   on the degrees keeps the remaining logarithms within quadratics. *)

(* integration.rubiExtension08_08DilogarithmByParts *)
Int[PolyLog[2,u_],x_Symbol] :=
  ConditionalExpression[x*PolyLog[2,u] + Int[x*D[u,x]*Log[1-u]/u,x],
    Unequal[u,0] && Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi]] /;
  RationalFunctionQ[u,x] && Not[FreeQ[u,x]] &&
  LeQ[Exponent[Numerator[Together[u]],x],2] && LeQ[Exponent[Denominator[Together[u]],x],2]

(* integration.rubiExtension08_08WeightedDilogarithmByParts *)
Int[(d_.+e_.*x_)^m_.*PolyLog[2,u_],x_Symbol] :=
  ConditionalExpression[(d+e*x)^(m+1)/(e*(m+1))*PolyLog[2,u] + 1/(e*(m+1))*Int[(d+e*x)^(m+1)*D[u,x]*Log[1-u]/u,x],
    Unequal[u,0] && Unequal[1-u,0] && Less[Abs[Arg[1-u]],Pi] && (GreaterEqual[m,0] || Unequal[d+e*x,0])] /;
  FreeQ[{d,e},x] && NeQ[e,0] && IntegerQ[m] && NeQ[m,-1] &&
  RationalFunctionQ[u,x] && Not[FreeQ[u,x]] &&
  LeQ[Exponent[Numerator[Together[u]],x],2] && LeQ[Exponent[Denominator[Together[u]],x],2]

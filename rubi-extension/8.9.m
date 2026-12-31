(* Extends 8.9 Product logarithm function.m and 2.1 Exponentials of linear functions.m.
   These proposed rules are not part of released Rubi. *)

(* Keep released constructive paths first. The two orientations are local
   alternatives: at a point outside the positive chart, try the negative
   chart. Do not splice their primitives across a cut. *)

(* integration.rubiExtension08_09PowerPositiveChart *)
Int[u_.*(c_.*ProductLog[a_.*x_^n_.])^p_., x_Symbol] :=
  With[{m=If[SameQ[u,1],0,If[SameQ[u,x],1,Part[u,2]]], z=a*x^n},
    With[{r=(m+1)/n,w=ProductLog[z]},
      With[{v=w,R=r,q=p+r},
        ConditionalExpression[(x*u*(c*w)^p/(Exp[R*v]*v^q))*((Subst[Int[E^(R*x)*x^(q-1),x],x,v] + Subst[Int[E^(R*x)*x^q,x],x,v])/n),
          Unequal[n,0] && Unequal[x,0] && Unequal[z+Exp[-1],0] && Less[Abs[Arg[z+Exp[-1]]],Pi] &&
          Unequal[v,0] && Less[Abs[Arg[v]],Pi]]]]] /;
  FreeQ[{a,n,c,p},x] && NeQ[a,0] && NeQ[n,0] && (SameQ[u,1] || SameQ[u,x] || (SameQ[Head[u],Power] && SameQ[Part[u,1],x] && FreeQ[Part[u,2],x]))

(* integration.rubiExtension08_09PowerNegativeChart *)
Int[u_.*(c_.*ProductLog[a_.*x_^n_.])^p_., x_Symbol] :=
  With[{m=If[SameQ[u,1],0,If[SameQ[u,x],1,Part[u,2]]], z=a*x^n},
    With[{r=(m+1)/n,w=ProductLog[z]},
      With[{v=-w,R=-r,q=p+r},
        ConditionalExpression[(x*u*(c*w)^p/(Exp[R*v]*v^q))*((Subst[Int[E^(R*x)*x^(q-1),x],x,v] - Subst[Int[E^(R*x)*x^q,x],x,v])/n),
          Unequal[n,0] && Unequal[x,0] && Unequal[z+Exp[-1],0] && Less[Abs[Arg[z+Exp[-1]]],Pi] &&
          Unequal[v,0] && Less[Abs[Arg[v]],Pi]]]]] /;
  FreeQ[{a,n,c,p},x] && NeQ[a,0] && NeQ[n,0] && (SameQ[u,1] || SameQ[u,x] || (SameQ[Head[u],Power] && SameQ[Part[u,1],x] && FreeQ[Part[u,2],x]))

(* integration.rubiExtension08_09JacobianPowerPositiveChart *)
Int[u_.*(c_.*ProductLog[a_.*x_^n_.])^p_./(d_+d_.*ProductLog[a_.*x_^n_.]), x_Symbol] :=
  With[{m=If[SameQ[u,1],0,If[SameQ[u,x],1,Part[u,2]]], z=a*x^n},
    With[{r=(m+1)/n,w=ProductLog[z]},
      With[{v=w,R=r,q=p+r},
        ConditionalExpression[(x*u*(c*w)^p/(Exp[R*v]*v^q))*(Subst[Int[E^(R*x)*x^(q-1),x],x,v]/(n*d)),
          Unequal[n,0] && Unequal[d,0] && Unequal[x,0] && Unequal[z+Exp[-1],0] && Less[Abs[Arg[z+Exp[-1]]],Pi] &&
          Unequal[v,0] && Less[Abs[Arg[v]],Pi]]]]] /;
  FreeQ[{a,n,c,p,d},x] && NeQ[a,0] && NeQ[n,0] && NeQ[d,0] && (SameQ[u,1] || SameQ[u,x] || (SameQ[Head[u],Power] && SameQ[Part[u,1],x] && FreeQ[Part[u,2],x]))

(* integration.rubiExtension08_09JacobianPowerNegativeChart *)
Int[u_.*(c_.*ProductLog[a_.*x_^n_.])^p_./(d_+d_.*ProductLog[a_.*x_^n_.]), x_Symbol] :=
  With[{m=If[SameQ[u,1],0,If[SameQ[u,x],1,Part[u,2]]], z=a*x^n},
    With[{r=(m+1)/n,w=ProductLog[z]},
      With[{v=-w,R=-r,q=p+r},
        ConditionalExpression[(x*u*(c*w)^p/(Exp[R*v]*v^q))*(Subst[Int[E^(R*x)*x^(q-1),x],x,v]/(n*d)),
          Unequal[n,0] && Unequal[d,0] && Unequal[x,0] && Unequal[z+Exp[-1],0] && Less[Abs[Arg[z+Exp[-1]]],Pi] &&
          Unequal[v,0] && Less[Abs[Arg[v]],Pi]]]]] /;
  FreeQ[{a,n,c,p,d},x] && NeQ[a,0] && NeQ[n,0] && NeQ[d,0] && (SameQ[u,1] || SameQ[u,x] || (SameQ[Head[u],Power] && SameQ[Part[u,1],x] && FreeQ[Part[u,2],x]))

(* integration.rubiExtension08_09JacobianOnlyPositiveChart *)
Int[u_./(d_+d_.*ProductLog[a_.*x_^n_.]), x_Symbol] :=
  With[{m=If[SameQ[u,1],0,If[SameQ[u,x],1,Part[u,2]]], z=a*x^n},
    With[{r=(m+1)/n,w=ProductLog[z]},
      With[{v=w,R=r,q=r},
        ConditionalExpression[(x*u*1/(Exp[R*v]*v^q))*(Subst[Int[E^(R*x)*x^(q-1),x],x,v]/(n*d)),
          Unequal[n,0] && Unequal[d,0] && Unequal[x,0] && Unequal[z+Exp[-1],0] && Less[Abs[Arg[z+Exp[-1]]],Pi] &&
          Unequal[v,0] && Less[Abs[Arg[v]],Pi]]]]] /;
  FreeQ[{a,n,d},x] && NeQ[a,0] && NeQ[n,0] && NeQ[d,0] && (SameQ[u,1] || SameQ[u,x] || (SameQ[Head[u],Power] && SameQ[Part[u,1],x] && FreeQ[Part[u,2],x]))

(* integration.rubiExtension08_09JacobianOnlyNegativeChart *)
Int[u_./(d_+d_.*ProductLog[a_.*x_^n_.]), x_Symbol] :=
  With[{m=If[SameQ[u,1],0,If[SameQ[u,x],1,Part[u,2]]], z=a*x^n},
    With[{r=(m+1)/n,w=ProductLog[z]},
      With[{v=-w,R=-r,q=r},
        ConditionalExpression[(x*u*1/(Exp[R*v]*v^q))*(Subst[Int[E^(R*x)*x^(q-1),x],x,v]/(n*d)),
          Unequal[n,0] && Unequal[d,0] && Unequal[x,0] && Unequal[z+Exp[-1],0] && Less[Abs[Arg[z+Exp[-1]]],Pi] &&
          Unequal[v,0] && Less[Abs[Arg[v]],Pi]]]]] /;
  FreeQ[{a,n,d},x] && NeQ[a,0] && NeQ[n,0] && NeQ[d,0] && (SameQ[u,1] || SameQ[u,x] || (SameQ[Head[u],Power] && SameQ[Part[u,1],x] && FreeQ[Part[u,2],x]))

(* For residuals preserve the released zero-rate and positive integer
   elementary routes. The negative-order step raises k towards -1. *)

(* integration.rubiExtension08_09NegativeMomentStep *)
Int[E^(r_.*x_)*x_^k_, x_Symbol] :=
  ConditionalExpression[(r*Int[E^(r*x)*x^(k+1),x]-Exp[r*x]*x^(k+1))/(-k-1),Unequal[x,0]] /;
  FreeQ[{r,k},x] && ILtQ[k,-1]

(* integration.rubiExtension08_09LogarithmicMoment *)
Int[E^(r_.*x_)/x_, x_Symbol] :=
  ConditionalExpression[Log[x]+r*x*HypergeometricPFQ[{1,1},{2,2},r*x],
    Unequal[x,0] && Less[Abs[Arg[x]],Pi]] /;
  FreeQ[r,x]

(* integration.rubiExtension08_09OrdinaryMoment *)
Int[E^(r_.*x_)*x_^k_., x_Symbol] :=
  With[{s=k+1},ConditionalExpression[x^s/s*HypergeometricPFQ[{s},{1+s},r*x],
    Unequal[x,0] && (Element[s,Integers] || Less[Abs[Arg[x]],Pi]) &&
    Not[Element[s,Integers] && LessEqual[s,0]]]] /;
  FreeQ[{r,k},x]

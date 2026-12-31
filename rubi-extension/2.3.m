(* Extends 2.3 Miscellaneous exponentials.m. These proposals are not part of released Rubi. *)

(* Matched weight and hyperbolic angle. Place before the general exponential
   substitution, which leaves this noninteger two-mode power unresolved. *)

(* integration.rubiExtension02_03MatchedHyperbolicSumPositiveMode *)
Int[E^(a_.+b_.*x_)*(g_.*Cosh[a_.+b_.*x_]+f_.*Sinh[a_.+b_.*x_])^n_, x_Symbol] :=
  With[{u=a+b*x, z=-((g-f)/(g+f))*Exp[-2*(a+b*x)], beta=-(n+1)/2},
    ((g*Cosh[a+b*x]+f*Sinh[a+b*x])^n/(Exp[n*u]*(1-z)^n))*
      (Exp[a+b*x]*Exp[n*u]*Hypergeometric2F1[-n,beta,1+beta,z]/((-2*b)*beta))] /;
  FreeQ[{a,b,f,g,n},x] && NeQ[b,0] && NeQ[g+f,0] && Not[IntegerQ[n]] && Not[GtQ[g-f,0] && LtQ[g+f,0]]

(* integration.rubiExtension02_03MatchedHyperbolicSumNegativeMode *)
Int[E^(a_.+b_.*x_)*(g_.*Cosh[a_.+b_.*x_]+f_.*Sinh[a_.+b_.*x_])^n_, x_Symbol] :=
  With[{u=-(a+b*x), z=-((g+f)/(g-f))*Exp[2*(a+b*x)], beta=(1-n)/2},
    ((g*Cosh[a+b*x]+f*Sinh[a+b*x])^n/(Exp[n*u]*(1-z)^n))*
      (Exp[a+b*x]*Exp[n*u]*Hypergeometric2F1[-n,beta,1+beta,z]/((2*b)*beta))] /;
  FreeQ[{a,b,f,g,n},x] && NeQ[b,0] && NeQ[g-f,0] && Not[IntegerQ[n]]

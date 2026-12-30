(* These rules follow the existing two-angle patterns, before the generic fallback. *)

(* integration.rubiExtension04_07AlignedSines *)
Int[u_.*Sin[a_.+b_.*x_]^m_*Sin[c_.+d_.*x_]^n_, x_Symbol] :=
  Cos[a-c]^m*Int[u*Sin[c+b*x]^(m+n), x] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && IntegersQ[m,n] && EqQ[Sin[a-c],0]

(* integration.rubiExtension04_07SplitSines *)
Int[u_.*Sin[a_.+b_.*x_]^m_*Sin[c_.+d_.*x_]^n_, x_Symbol] :=
  With[{r=-m, s=-n, p=Sin[a-c]}, With[{w=r+s-1},
    Sum[Int[u*Binomial[w,i]*(Cos[c+b*x]/p)^i*(-Cos[a+b*x]/p)^(w-i)*
      Sin[a+b*x]^(i-r)*Sin[c+b*x]^(w-i-s), x], {i,0,w}]]] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && NeQ[Sin[a-c],0]

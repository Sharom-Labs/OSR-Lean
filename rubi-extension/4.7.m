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

(* integration.rubiExtension04_07AlignedCosines *)
Int[u_.*Cos[a_.+b_.*x_]^m_*Cos[c_.+d_.*x_]^n_, x_Symbol] :=
  Cos[a-c]^m*Int[u*Cos[c+b*x]^(m+n), x] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && IntegersQ[m,n] && EqQ[Sin[a-c],0]

(* integration.rubiExtension04_07SplitCosines *)
Int[u_.*Cos[a_.+b_.*x_]^m_*Cos[c_.+d_.*x_]^n_, x_Symbol] :=
  With[{r=-m, s=-n, p=Sin[a-c]}, With[{w=r+s-1},
    Sum[Int[u*Binomial[w,i]*(-Sin[c+b*x]/p)^i*(Sin[a+b*x]/p)^(w-i)*
      Cos[a+b*x]^(i-r)*Cos[c+b*x]^(w-i-s), x], {i,0,w}]]] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && NeQ[Sin[a-c],0]

(* integration.rubiExtension04_07AlignedSineCosine *)
Int[u_.*Sin[a_.+b_.*x_]^m_*Cos[c_.+d_.*x_]^n_, x_Symbol] :=
  Sin[a-c]^m*Int[u*Cos[c+b*x]^(m+n), x] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && IntegersQ[m,n] && EqQ[Cos[a-c],0]

(* integration.rubiExtension04_07SplitSineCosine *)
Int[u_.*Sin[a_.+b_.*x_]^m_*Cos[c_.+d_.*x_]^n_, x_Symbol] :=
  With[{r=-m, s=-n, p=Cos[a-c]}, With[{w=r+s-1},
    Sum[Int[u*Binomial[w,i]*(Sin[c+b*x]/p)^i*(Cos[a+b*x]/p)^(w-i)*
      Sin[a+b*x]^(i-r)*Cos[c+b*x]^(w-i-s), x], {i,0,w}]]] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && NeQ[Cos[a-c],0]

(* integration.rubiExtension04_07ExpandSineAtSine *)
Int[u_.*Sin[a_.+b_.*x_]^p_.*Sin[c_.+d_.*x_]^m_, x_Symbol] :=
  Sum[Int[u*Binomial[p,i]*(Cos[a-c]*Sin[c+b*x])^i*(Sin[a-c]*Cos[c+b*x])^(p-i)*Sin[c+b*x]^m, x], {i,0,p}] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension04_07ExpandSineAtCosine *)
Int[u_.*Sin[a_.+b_.*x_]^p_.*Cos[c_.+d_.*x_]^m_, x_Symbol] :=
  Sum[Int[u*Binomial[p,i]*(Cos[a-c]*Sin[c+b*x])^i*(Sin[a-c]*Cos[c+b*x])^(p-i)*Cos[c+b*x]^m, x], {i,0,p}] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension04_07ExpandCosineAtSine *)
Int[u_.*Cos[a_.+b_.*x_]^p_.*Sin[c_.+d_.*x_]^m_, x_Symbol] :=
  Sum[Int[u*Binomial[p,i]*(Cos[a-c]*Cos[c+b*x])^i*(-Sin[a-c]*Sin[c+b*x])^(p-i)*Sin[c+b*x]^m, x], {i,0,p}] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension04_07ExpandCosineAtCosine *)
Int[u_.*Cos[a_.+b_.*x_]^p_.*Cos[c_.+d_.*x_]^m_, x_Symbol] :=
  Sum[Int[u*Binomial[p,i]*(Cos[a-c]*Cos[c+b*x])^i*(-Sin[a-c]*Sin[c+b*x])^(p-i)*Cos[c+b*x]^m, x], {i,0,p}] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

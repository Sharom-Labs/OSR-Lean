(* Hyperbolic analogues: after the existing specialized patterns. *)

(* integration.rubiExtension06_07AlignedSinesHyperbolic *)
Int[u_.*Sinh[a_.+b_.*x_]^m_*Sinh[c_.+d_.*x_]^n_, x_Symbol] :=
  Cosh[a-c]^m*Int[u*Sinh[c+b*x]^(m+n), x] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && IntegersQ[m,n] && EqQ[Sinh[a-c],0]

(* integration.rubiExtension06_07SplitSinesHyperbolic *)
Int[u_.*Sinh[a_.+b_.*x_]^m_*Sinh[c_.+d_.*x_]^n_, x_Symbol] :=
  With[{r=-m, s=-n, p=Sinh[a-c]}, With[{w=r+s-1},
    Sum[Int[u*Binomial[w,i]*(Cosh[c+b*x]/p)^i*(-Cosh[a+b*x]/p)^(w-i)*
      Sinh[a+b*x]^(i-r)*Sinh[c+b*x]^(w-i-s), x], {i,0,w}]]] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && NeQ[Sinh[a-c],0]

(* integration.rubiExtension06_07AlignedCosinesHyperbolic *)
Int[u_.*Cosh[a_.+b_.*x_]^m_*Cosh[c_.+d_.*x_]^n_, x_Symbol] :=
  Cosh[a-c]^m*Int[u*Cosh[c+b*x]^(m+n), x] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && IntegersQ[m,n] && EqQ[Sinh[a-c],0]

(* integration.rubiExtension06_07SplitCosinesHyperbolic *)
Int[u_.*Cosh[a_.+b_.*x_]^m_*Cosh[c_.+d_.*x_]^n_, x_Symbol] :=
  With[{r=-m, s=-n, p=Sinh[a-c]}, With[{w=r+s-1},
    Sum[Int[u*Binomial[w,i]*(-Sinh[c+b*x]/p)^i*(Sinh[a+b*x]/p)^(w-i)*
      Cosh[a+b*x]^(i-r)*Cosh[c+b*x]^(w-i-s), x], {i,0,w}]]] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && NeQ[Sinh[a-c],0]

(* integration.rubiExtension06_07SplitSineCosineHyperbolic *)
Int[u_.*Sinh[a_.+b_.*x_]^m_*Cosh[c_.+d_.*x_]^n_, x_Symbol] :=
  With[{r=-m, s=-n, p=Cosh[a-c]}, With[{w=r+s-1},
    Sum[Int[u*Binomial[w,i]*(-Sinh[c+b*x]/p)^i*(Cosh[a+b*x]/p)^(w-i)*
      Sinh[a+b*x]^(i-r)*Cosh[c+b*x]^(w-i-s), x], {i,0,w}]]] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && NeQ[Cosh[a-c],0]

(* integration.rubiExtension06_07ExpandSineAtSine *)
Int[u_.*Sinh[a_.+b_.*x_]^p_.*Sinh[c_.+d_.*x_]^m_, x_Symbol] :=
  Sum[Int[u*Binomial[p,i]*(Cosh[a-c]*Sinh[c+b*x])^i*(Sinh[a-c]*Cosh[c+b*x])^(p-i)*Sinh[c+b*x]^m, x], {i,0,p}] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension06_07ExpandSineAtCosine *)
Int[u_.*Sinh[a_.+b_.*x_]^p_.*Cosh[c_.+d_.*x_]^m_, x_Symbol] :=
  Sum[Int[u*Binomial[p,i]*(Cosh[a-c]*Sinh[c+b*x])^i*(Sinh[a-c]*Cosh[c+b*x])^(p-i)*Cosh[c+b*x]^m, x], {i,0,p}] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension06_07ExpandCosineAtSine *)
Int[u_.*Cosh[a_.+b_.*x_]^p_.*Sinh[c_.+d_.*x_]^m_, x_Symbol] :=
  Sum[Int[u*Binomial[p,i]*(Cosh[a-c]*Cosh[c+b*x])^i*(Sinh[a-c]*Sinh[c+b*x])^(p-i)*Sinh[c+b*x]^m, x], {i,0,p}] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension06_07ExpandCosineAtCosine *)
Int[u_.*Cosh[a_.+b_.*x_]^p_.*Cosh[c_.+d_.*x_]^m_, x_Symbol] :=
  Sum[Int[u*Binomial[p,i]*(Cosh[a-c]*Cosh[c+b*x])^i*(Sinh[a-c]*Sinh[c+b*x])^(p-i)*Cosh[c+b*x]^m, x], {i,0,p}] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* Extends Rubi 6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m.
   Try released constructive rules first, before the inert fallback.
   None of these rules is part of released Rubi. *)

(* integration.rubiExtension06_07AlignedSinesHyperbolic *)
Int[u_.*Sinh[a_.+b_.*x_]^m_.*Sinh[c_.+d_.*x_]^n_., x_Symbol] :=
  Cosh[a-c]^m*Int[u*Sinh[c+b*x]^(m+n), x] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && IntegersQ[m,n] && EqQ[Sinh[a-c],0]

(* integration.rubiExtension06_07SplitSinesHyperbolic *)
Int[u_.*Sinh[a_.+b_.*x_]^m_.*Sinh[c_.+d_.*x_]^n_., x_Symbol] :=
  With[{r=-m, s=-n, p=Sinh[a-c]}, With[{w=r+s-1},
    Total[Table[Int[u*Binomial[w,i]*(Cosh[c+b*x]/p)^i*(-Cosh[a+b*x]/p)^(w-i)*
      Sinh[a+b*x]^(i-r)*Sinh[c+b*x]^(w-i-s), x], {i,0,w}]]]] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && NeQ[Sinh[a-c],0]

(* integration.rubiExtension06_07AlignedCosinesHyperbolic *)
Int[u_.*Cosh[a_.+b_.*x_]^m_.*Cosh[c_.+d_.*x_]^n_., x_Symbol] :=
  Cosh[a-c]^m*Int[u*Cosh[c+b*x]^(m+n), x] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && IntegersQ[m,n] && EqQ[Sinh[a-c],0]

(* integration.rubiExtension06_07SplitCosinesHyperbolic *)
Int[u_.*Cosh[a_.+b_.*x_]^m_.*Cosh[c_.+d_.*x_]^n_., x_Symbol] :=
  With[{r=-m, s=-n, p=Sinh[a-c]}, With[{w=r+s-1},
    Total[Table[Int[u*Binomial[w,i]*(-Sinh[c+b*x]/p)^i*(Sinh[a+b*x]/p)^(w-i)*
      Cosh[a+b*x]^(i-r)*Cosh[c+b*x]^(w-i-s), x], {i,0,w}]]]] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && NeQ[Sinh[a-c],0]

(* integration.rubiExtension06_07SplitSineCosineHyperbolic *)
Int[u_.*Sinh[a_.+b_.*x_]^m_.*Cosh[c_.+d_.*x_]^n_., x_Symbol] :=
  With[{r=-m, s=-n, p=Cosh[a-c]}, With[{w=r+s-1},
    Total[Table[Int[u*Binomial[w,i]*(-Sinh[c+b*x]/p)^i*(Cosh[a+b*x]/p)^(w-i)*
      Sinh[a+b*x]^(i-r)*Cosh[c+b*x]^(w-i-s), x], {i,0,w}]]]] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && NeQ[Cosh[a-c],0]

(* integration.rubiExtension06_07ExpandSineAtSine *)
Int[u_.*Sinh[a_.+b_.*x_]^p_.*Sinh[c_.+d_.*x_]^m_., x_Symbol] :=
  Total[Table[Int[u*Binomial[p,i]*If[EqQ[i,0],1,(Cosh[a-c]*Sinh[c+b*x])^i]*If[EqQ[p-i,0],1,(Sinh[a-c]*Cosh[c+b*x])^(p-i)]*Sinh[c+b*x]^m, x], {i,0,p}]] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension06_07ExpandSineAtCosine *)
Int[u_.*Sinh[a_.+b_.*x_]^p_.*Cosh[c_.+d_.*x_]^m_., x_Symbol] :=
  Total[Table[Int[u*Binomial[p,i]*If[EqQ[i,0],1,(Cosh[a-c]*Sinh[c+b*x])^i]*If[EqQ[p-i,0],1,(Sinh[a-c]*Cosh[c+b*x])^(p-i)]*Cosh[c+b*x]^m, x], {i,0,p}]] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension06_07ExpandCosineAtSine *)
Int[u_.*Cosh[a_.+b_.*x_]^p_.*Sinh[c_.+d_.*x_]^m_., x_Symbol] :=
  Total[Table[Int[u*Binomial[p,i]*If[EqQ[i,0],1,(Cosh[a-c]*Cosh[c+b*x])^i]*If[EqQ[p-i,0],1,(Sinh[a-c]*Sinh[c+b*x])^(p-i)]*Sinh[c+b*x]^m, x], {i,0,p}]] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension06_07ExpandCosineAtCosine *)
Int[u_.*Cosh[a_.+b_.*x_]^p_.*Cosh[c_.+d_.*x_]^m_., x_Symbol] :=
  Total[Table[Int[u*Binomial[p,i]*If[EqQ[i,0],1,(Cosh[a-c]*Cosh[c+b*x])^i]*If[EqQ[p-i,0],1,(Sinh[a-c]*Sinh[c+b*x])^(p-i)]*Cosh[c+b*x]^m, x], {i,0,p}]] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension06_07NormalizeHeads *)
Int[u_.*F_[a_.+b_.*x_]^m_.*G_[c_.+d_.*x_]^n_.,x_Symbol] :=
  With[{p=Switch[F,Sinh,m,Cosh,0,Tanh,m,Coth,-m,Sech,0,Csch,-m],q=Switch[F,Sinh,0,Cosh,m,Tanh,-m,Coth,m,Sech,-m,Csch,0],
    r=Switch[G,Sinh,n,Cosh,0,Tanh,n,Coth,-n,Sech,0,Csch,-n],s=Switch[G,Sinh,0,Cosh,n,Tanh,-n,Coth,n,Sech,-n,Csch,0]},
    Int[u*Sinh[a+b*x]^p*Cosh[a+b*x]^q*Sinh[c+b*x]^r*Cosh[c+b*x]^s,x]] /;
  FreeQ[{u,a,b,c,d,m,n},x] &&
  MemberQ[{Sinh,Cosh,Tanh,Coth,Sech,Csch},F] && MemberQ[{Sinh,Cosh,Tanh,Coth,Sech,Csch},G] && IntegersQ[m,n] && NeQ[b,0] && EqQ[d,b] && NeQ[a,c] &&
  (MemberQ[{Tanh,Coth,Sech,Csch},F] || MemberQ[{Tanh,Coth,Sech,Csch},G])

(* integration.rubiExtension06_07ReflectAndNormalize *)
Int[u_.*F_[a_.+b_.*x_]^m_.*G_[c_.+d_.*x_]^n_.,x_Symbol] :=
  With[{p=Switch[F,Sinh,m,Cosh,0,Tanh,m,Coth,-m,Sech,0,Csch,-m],q=Switch[F,Sinh,0,Cosh,m,Tanh,-m,Coth,m,Sech,-m,Csch,0],
    r=Switch[G,Sinh,n,Cosh,0,Tanh,n,Coth,-n,Sech,0,Csch,-n],s=Switch[G,Sinh,0,Cosh,n,Tanh,-n,Coth,n,Sech,-n,Csch,0]},
    (-1)^r*Int[u*Sinh[a+b*x]^p*Cosh[a+b*x]^q*Sinh[-c+b*x]^r*Cosh[-c+b*x]^s,x]] /;
  FreeQ[{u,a,b,c,d,m,n},x] &&
  MemberQ[{Sinh,Cosh,Tanh,Coth,Sech,Csch},F] && MemberQ[{Sinh,Cosh,Tanh,Coth,Sech,Csch},G] && IntegersQ[m,n] && NeQ[b,0] && EqQ[d,-b]

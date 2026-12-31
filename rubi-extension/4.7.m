(* Extends Rubi 4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m
   and 4.7.7 F^(c (a+b x)) trig(d+e x)^n.m.
   Try released constructive rules first, before the inert fallback.
   None of these rules is part of released Rubi. *)

(* integration.rubiExtension04_07AlignedSines *)
Int[u_.*Sin[a_.+b_.*x_]^m_.*Sin[c_.+d_.*x_]^n_., x_Symbol] :=
  Cos[a-c]^m*Int[u*Sin[c+b*x]^(m+n), x] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && IntegersQ[m,n] && EqQ[Sin[a-c],0]

(* integration.rubiExtension04_07SplitSines *)
Int[u_.*Sin[a_.+b_.*x_]^m_.*Sin[c_.+d_.*x_]^n_., x_Symbol] :=
  With[{r=-m, s=-n, p=Sin[a-c]}, With[{w=r+s-1},
    Total[Table[Int[u*Binomial[w,i]*(Cos[c+b*x]/p)^i*(-Cos[a+b*x]/p)^(w-i)*
      Sin[a+b*x]^(i-r)*Sin[c+b*x]^(w-i-s), x], {i,0,w}]]]] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && NeQ[Sin[a-c],0]

(* integration.rubiExtension04_07AlignedCosines *)
Int[u_.*Cos[a_.+b_.*x_]^m_.*Cos[c_.+d_.*x_]^n_., x_Symbol] :=
  Cos[a-c]^m*Int[u*Cos[c+b*x]^(m+n), x] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && IntegersQ[m,n] && EqQ[Sin[a-c],0]

(* integration.rubiExtension04_07SplitCosines *)
Int[u_.*Cos[a_.+b_.*x_]^m_.*Cos[c_.+d_.*x_]^n_., x_Symbol] :=
  With[{r=-m, s=-n, p=Sin[a-c]}, With[{w=r+s-1},
    Total[Table[Int[u*Binomial[w,i]*(-Sin[c+b*x]/p)^i*(Sin[a+b*x]/p)^(w-i)*
      Cos[a+b*x]^(i-r)*Cos[c+b*x]^(w-i-s), x], {i,0,w}]]]] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && NeQ[Sin[a-c],0]

(* integration.rubiExtension04_07AlignedSineCosine *)
Int[u_.*Sin[a_.+b_.*x_]^m_.*Cos[c_.+d_.*x_]^n_., x_Symbol] :=
  Sin[a-c]^m*Int[u*Cos[c+b*x]^(m+n), x] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && IntegersQ[m,n] && EqQ[Cos[a-c],0]

(* integration.rubiExtension04_07SplitSineCosine *)
Int[u_.*Sin[a_.+b_.*x_]^m_.*Cos[c_.+d_.*x_]^n_., x_Symbol] :=
  With[{r=-m, s=-n, p=Cos[a-c]}, With[{w=r+s-1},
    Total[Table[Int[u*Binomial[w,i]*(Sin[c+b*x]/p)^i*(Cos[a+b*x]/p)^(w-i)*
      Sin[a+b*x]^(i-r)*Cos[c+b*x]^(w-i-s), x], {i,0,w}]]]] /;
  FreeQ[{a,b,c,d,m,n}, x] && EqQ[d,b] && ILtQ[m,0] && ILtQ[n,0] && NeQ[Cos[a-c],0]

(* integration.rubiExtension04_07ExpandSineAtSine *)
Int[u_.*Sin[a_.+b_.*x_]^p_.*Sin[c_.+d_.*x_]^m_., x_Symbol] :=
  Total[Table[Int[u*Binomial[p,i]*If[EqQ[i,0],1,(Cos[a-c]*Sin[c+b*x])^i]*If[EqQ[p-i,0],1,(Sin[a-c]*Cos[c+b*x])^(p-i)]*Sin[c+b*x]^m, x], {i,0,p}]] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension04_07ExpandSineAtCosine *)
Int[u_.*Sin[a_.+b_.*x_]^p_.*Cos[c_.+d_.*x_]^m_., x_Symbol] :=
  Total[Table[Int[u*Binomial[p,i]*If[EqQ[i,0],1,(Cos[a-c]*Sin[c+b*x])^i]*If[EqQ[p-i,0],1,(Sin[a-c]*Cos[c+b*x])^(p-i)]*Cos[c+b*x]^m, x], {i,0,p}]] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension04_07ExpandCosineAtSine *)
Int[u_.*Cos[a_.+b_.*x_]^p_.*Sin[c_.+d_.*x_]^m_., x_Symbol] :=
  Total[Table[Int[u*Binomial[p,i]*If[EqQ[i,0],1,(Cos[a-c]*Cos[c+b*x])^i]*If[EqQ[p-i,0],1,(-Sin[a-c]*Sin[c+b*x])^(p-i)]*Sin[c+b*x]^m, x], {i,0,p}]] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension04_07ExpandCosineAtCosine *)
Int[u_.*Cos[a_.+b_.*x_]^p_.*Cos[c_.+d_.*x_]^m_., x_Symbol] :=
  Total[Table[Int[u*Binomial[p,i]*If[EqQ[i,0],1,(Cos[a-c]*Cos[c+b*x])^i]*If[EqQ[p-i,0],1,(-Sin[a-c]*Sin[c+b*x])^(p-i)]*Cos[c+b*x]^m, x], {i,0,p}]] /;
  FreeQ[{a,b,c,d,p,m}, x] && EqQ[d,b] && NeQ[a,c] && IGtQ[p,0] && ILtQ[m,0]

(* integration.rubiExtension04_07NormalizeHeads *)
Int[u_.*F_[a_.+b_.*x_]^m_.*G_[c_.+d_.*x_]^n_.,x_Symbol] :=
  With[{p=Switch[F,Sin,m,Cos,0,Tan,m,Cot,-m,Sec,0,Csc,-m],q=Switch[F,Sin,0,Cos,m,Tan,-m,Cot,m,Sec,-m,Csc,0],
    r=Switch[G,Sin,n,Cos,0,Tan,n,Cot,-n,Sec,0,Csc,-n],s=Switch[G,Sin,0,Cos,n,Tan,-n,Cot,n,Sec,-n,Csc,0]},
    Int[u*Sin[a+b*x]^p*Cos[a+b*x]^q*Sin[c+b*x]^r*Cos[c+b*x]^s,x]] /;
  FreeQ[{u,a,b,c,d,m,n},x] &&
  MemberQ[{Sin,Cos,Tan,Cot,Sec,Csc},F] && MemberQ[{Sin,Cos,Tan,Cot,Sec,Csc},G] && IntegersQ[m,n] && NeQ[b,0] && EqQ[d,b] && NeQ[a,c] &&
  (MemberQ[{Tan,Cot,Sec,Csc},F] || MemberQ[{Tan,Cot,Sec,Csc},G])

(* integration.rubiExtension04_07ReflectAndNormalize *)
Int[u_.*F_[a_.+b_.*x_]^m_.*G_[c_.+d_.*x_]^n_.,x_Symbol] :=
  With[{p=Switch[F,Sin,m,Cos,0,Tan,m,Cot,-m,Sec,0,Csc,-m],q=Switch[F,Sin,0,Cos,m,Tan,-m,Cot,m,Sec,-m,Csc,0],
    r=Switch[G,Sin,n,Cos,0,Tan,n,Cot,-n,Sec,0,Csc,-n],s=Switch[G,Sin,0,Cos,n,Tan,-n,Cot,n,Sec,-n,Csc,0]},
    (-1)^r*Int[u*Sin[a+b*x]^p*Cos[a+b*x]^q*Sin[-c+b*x]^r*Cos[-c+b*x]^s,x]] /;
  FreeQ[{u,a,b,c,d,m,n},x] &&
  MemberQ[{Sin,Cos,Tan,Cot,Sec,Csc},F] && MemberQ[{Sin,Cos,Tan,Cot,Sec,Csc},G] && IntegersQ[m,n] && NeQ[b,0] && EqQ[d,-b]

(* integration.rubiExtension04_07ExpandDifferentSlopeHarmonics *)
Int[u_.*F_[a_.+b_.*x_]^m_.*G_[c_.+d_.*x_]^n_.,x_Symbol] :=
  With[{q=Switch[F,Sin,-1,Cos,1],k=Switch[F,Sin,I,Cos,1]},
    u/(2*k)^m*Total[Table[Binomial[m,j]*q^j*E^(I*(m-2*j)*a)*
      Int[E^(I*(m-2*j)*b*x)*G[c+d*x]^n,x],{j,0,m}]]] /;
  FreeQ[{u,a,b,c,d,m,n},x] && MemberQ[{Sin,Cos},F] && MemberQ[{Sec,Csc,Tan,Cot},G] &&
  IGtQ[m,0] && IGtQ[n,0] && NeQ[b,0] && NeQ[d,0] && NeQ[d,b] && NeQ[d,-b]

(* 4.7.7: after the corresponding released #22 or #24 fails its Gauss cut
   check. The local domain depends on x, so it is not an Int selector. *)

(* integration.rubiExtension04_07ReciprocalGaussChart *)
Int[E^(r_.*x_)*G_[c_.+d_.*x_]^n_.,x_Symbol] :=
  With[{s=Switch[G,Sec,-1,Csc,1],k=Switch[G,Sec,2,Csc,2*I],p=r-I*n*d},
    With[{q=p/(-2*I*d),z=s*E^(-2*I*(c+d*x))},
      ConditionalExpression[k^n*E^(-I*n*(c+d*x))*E^(r*x)/p*Hypergeometric2F1[n,q,1+q,z],
        Not[Element[q,Integers] && LessEqual[q,0]] && (Unequal[Arg[z],0] || Less[Abs[z],1])]]] /;
  FreeQ[{r,c,d,n},x] && MemberQ[{Sec,Csc},G] && IGtQ[n,0] && NeQ[d,0]

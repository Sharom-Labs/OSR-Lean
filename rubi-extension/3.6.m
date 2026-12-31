(* Extends 3.5 Miscellaneous logarithms.m; these rules are not part of released Rubi.
   Try these two-term derivative recognizers before distributing Int over Plus.
   The affine difference is matched in expanded form. *)

(* integration.rubiExtension03_06MobiusLogQuotient *)
Int[k_./((c_.+d_.*x_)*(e_.+f_.*x_)*Log[(a_.+b_.*x_)/(c_.+d_.*x_)])+k_.*Log[1-(a_.+b_.*x_)/(c_.+d_.*x_)]/((a_.+b_.*x_)*(c_.+d_.*x_)*Log[(a_.+b_.*x_)/(c_.+d_.*x_)]^2),x_Symbol] :=
  -k*Log[1-(a+b*x)/(c+d*x)]/((b*c-a*d)*Log[(a+b*x)/(c+d*x)]) /;
FreeQ[{a,b,c,d,e,f,k},x] && EqQ[e,c-a] && EqQ[f,d-b] && NeQ[b*c-a*d,0]

(* integration.rubiExtension03_06MobiusLogQuotientReciprocal *)
Int[-k_./((a_.+b_.*x_)*(e_.+f_.*x_)*Log[(a_.+b_.*x_)/(c_.+d_.*x_)])+k_.*Log[1-(c_.+d_.*x_)/(a_.+b_.*x_)]/((a_.+b_.*x_)*(c_.+d_.*x_)*Log[(a_.+b_.*x_)/(c_.+d_.*x_)]^2),x_Symbol] :=
  -k*Log[1-(c+d*x)/(a+b*x)]/((b*c-a*d)*Log[(a+b*x)/(c+d*x)]) /;
FreeQ[{a,b,c,d,e,f,k},x] && EqQ[e,a-c] && EqQ[f,b-d] && NeQ[b*c-a*d,0]

(* integration.rubiExtension03_06MobiusLogQuotientStationary *)
Int[k_./((c_.+d_.*x_)*(e_.+f_.*x_)*Log[(a_.+b_.*x_)/(c_.+d_.*x_)])+k_.*Log[1-(a_.+b_.*x_)/(c_.+d_.*x_)]/((a_.+b_.*x_)*(c_.+d_.*x_)*Log[(a_.+b_.*x_)/(c_.+d_.*x_)]^2),x_Symbol] :=
  With[{r=b/d},-(k/((1-r)*Log[r])+k*Log[1-r]/(r*Log[r]^2))/(d*(c+d*x))] /;
FreeQ[{a,b,c,d,e,f,k},x] && EqQ[e,c-a] && EqQ[f,d-b] && EqQ[b*c-a*d,0] && NeQ[d,0]

(* integration.rubiExtension03_06MobiusLogQuotientStationaryReciprocal *)
Int[-k_./((a_.+b_.*x_)*(e_.+f_.*x_)*Log[(a_.+b_.*x_)/(c_.+d_.*x_)])+k_.*Log[1-(c_.+d_.*x_)/(a_.+b_.*x_)]/((a_.+b_.*x_)*(c_.+d_.*x_)*Log[(a_.+b_.*x_)/(c_.+d_.*x_)]^2),x_Symbol] :=
  With[{r=b/d},-(-k/(r*(r-1)*Log[r])+k*Log[1-1/r]/(r*Log[r]^2))/(d*(c+d*x))] /;
FreeQ[{a,b,c,d,e,f,k},x] && EqQ[e,a-c] && EqQ[f,b-d] && EqQ[b*c-a*d,0] && NeQ[d,0]

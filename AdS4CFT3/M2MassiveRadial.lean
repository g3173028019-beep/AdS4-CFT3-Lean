import AdS4CFT3.M2MassiveWick
/-! # Gauge-neutral offdiagonal cancellation with a nonzero real adjoint shift -/
namespace AdS4CFT3.M2MassiveRadial
noncomputable section
open Finset MeasureTheory Real MvPolynomial M2GasLoopAlgebra M2GasLoopIBP M2GasLoopIntegral M2GasCenterShift M2GaugeDiagonal M2FramingWick M2FramedKMS M2ColorTestAlgebra M2NonabelianWard M2GaugeCovariants M2TwistedTrace M2MassiveWick
open M2FramingWick.Letter
open scoped BigOperators
variable {n:ℕ}
lemma pair_chars (r:Letter n→ℝ)(a b:Letter n):chars r (gen a*gen b)=(r a*r b) • (gen a*gen b):=by
  have e(c:Letter n):chars r (gen c)=r c • gen c:=by change chars r (mon [c])=_;rw [chars_mon];simp [gen]
  rw [map_mul,e,e,smul_mul_assoc,mul_smul_comm,smul_smul]
lemma uncharged (u:ℝ)(i j:Fin n):rotation u (mu i j)=mu i j:=by
  simp only [mu,M2MassiveWick.rotation,map_sum,map_sub,map_add,pair_chars,weightM,flavor,mul_one,mul_zero,exp_zero,neg_mul_neg,one_smul,mul_neg_one,
    ←exp_add,add_neg_cancel,one_mul,neg_neg]
lemma boost_mu (z:Cfg n)(i j:Fin n):boost z (mu i j)=exp (-(2*(z i-z j))) • mu i j:=by
  have a(k:Fin n): -(2*(z i-z k))+ -(2*(z k-z j))= -(2*(z i-z j)):=by ring
  have b(k:Fin n): -(2*(z k-z j))+ -(2*(z i-z k))= -(2*(z i-z j)):=by ring
  have c: -(2*(-z j))+ -(2*z i)= -(2*(z i-z j)):=by ring
  simp only [mu,boost,map_sum,map_sub,map_add,pair_chars,root,←exp_add,a,b,c,smul_add,smul_sub,Finset.smul_sum]
theorem mu_kms (u:ℝ)(z:Cfg n)(i j:Fin n)(B:E n):ev u z (val (B*mu i j))=
    exp (-(2*(z i-z j)))*ev u z (val (mu i j*B)):=by
  have h:=mass_open u z B (mu i j);simpa only [uncharged,boost_mu,smul_mul_assoc,map_smul,smul_eq_mul] using h
def sample (u:ℝ)(B:Test n)(z:Cfg n)(i:Fin n):ℝ:=ev u z (val (B i i))
def entry (u:ℝ)(B:Test n)(z:Cfg n)(i j:Fin n):ℝ:=ev u z (val (mu i j*B j i))
lemma off_elem (u:ℝ){B:Test n}(h:Cov B)(z:Cfg n)(hz:Function.Injective z)(i j:Fin n)(ne:i≠j):
    entry u B z i j= -(1+cot z i j)*(sample u B z i-sample u B z j):=by
  have ho:=congrArg (ev u z) (root_test h i j)
  simp only [map_sub,map_smul,smul_eq_mul,mu_kms] at ho
  have co:=root_coefficient (z i-z j) (sub_ne_zero.mpr (hz.ne ne))
  have hn:1-exp (-(2*(z i-z j)))≠0:=by intro e;rw [e,zero_mul] at co;norm_num at co
  apply mul_left_cancel₀ hn;unfold entry sample M2NonabelianWard.cot tij
  have eq(u v t:ℝ):u*(-v*t)= -(u*v)*t:=by ring
  rw [eq,co];linear_combination ho
lemma off_cancel (u:ℝ){B:Test n}(h:Cov B)(z:Cfg n)(hz:Function.Injective z):
    off (entry u B z)= -2*(∑i:Fin n,row (cot z) i*sample u B z i):=by
  let v:=sample u B z
  have p(i j:Fin n):(if i=j then 0 else entry u B z i j)= -(v i-v j)-cot z i j*(v i-v j):=by
    by_cases e:i=j
    · subst j;simp
    · rw [if_neg e,off_elem u h z hz i j e];unfold v;ring
  rw [off,congrArg grid (funext fun i=>funext fun j=>p i j),grid_sub,grid_neg]
  have a:grid (fun i j=>v i-v j)=0:=anti_sum (by intro i j;ring)
  rw [a,←paired_sum (cot_swap z) v];ring
def skewEdge (u:ℝ)(z:Cfg n)(i j:Fin n):ℝ:=tanh (z i-z j+u)-tanh (z j-z i+u)
def correction (u:ℝ)(z:Cfg n)(i:Fin n):ℝ:=2*row (tij z) i-row (skewEdge u z) i
lemma massive_diag (u:ℝ)(z:Cfg n)(i:Fin n):ev u z (diagonalP i)=t z i-1+row (skewEdge u z) i:=by
  simp [diagonalP,ev,nodeP,edgeP,shiftedArg,t,row,skewEdge]
theorem radial (u:ℝ){B:Test n}(h:Cov B)(z:Cfg n)(hz:Function.Injective z):
    ev u z (M2NonabelianWard.residual B)= -(∑i:Fin n,(ev u z (shift i (val (B i i)))+(score z i+correction u z i)*sample u B z i)):=by
  let L:=entry u B z
  let df(i:Fin n):=ev u z (shift i (val (B i i)))
  have di(i:Fin n):L i i=(t z i-1+row (skewEdge u z) i)*sample u B z i-df i:=by
    dsimp [L,entry,df,sample];rw [M2ColorTestAlgebra.diagonal,map_sub,map_mul,massive_diag]
  have g:grid L=off L+(∑i:Fin n,L i i):=by rw [off_eq];ring
  change ev u z ((∑i:Fin n,∑j:Fin n,val (mu i j*B j i))+∑i:Fin n,val (B i i))=_
  simp only [map_add,map_sum]
  change grid L+(∑i:Fin n,sample u B z i)=_
  rw [g,off_cancel u h z hz]
  have term(i:Fin n): -2*(row (cot z) i*sample u B z i)+L i i+sample u B z i=
      -(df i+(score z i+correction u z i)*sample u B z i):=by rw [di,cot_row];unfold score correction;ring
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib];simp_rw [term];rw [sum_neg_distrib]
#print axioms radial
lemma massive_var_deriv (u:ℝ)(i:Fin n)(s:Pair n)(z:Cfg n)(r:ℝ):
    HasDerivAt (fun v=>tanh (shiftedArg u (Function.update z i v) s)) (ev u (Function.update z i r) (shift i (X s))) r:=by
  rw [shiftX];simp only [ev,map_mul,aeval_C,map_sub,map_one,map_pow,aeval_X]
  cases s with
  | inl j=>
    change HasDerivAt (fun v=>tanh (Function.update z i v j)) (d i j*(1-tanh (Function.update z i r j)^2)) r
    convert (dt _).comp r (coordinate i j z r) using 1 <;>first | rfl | rw [M2OrderedWickProgram.sech_sq];ring
  | inr ab=>
    rcases ab with ⟨a,b⟩
    change HasDerivAt (fun v=>tanh (Function.update z i v a-Function.update z i v b+u)) ((d i a-d i b)*(1-tanh (Function.update z i r a-Function.update z i r b+u)^2)) r
    convert (dt _).comp r (((coordinate i a z r).sub (coordinate i b z r)).add_const u) using 1 <;>first |rfl | (rw [M2OrderedWickProgram.sech_sq];simp only [Pi.sub_apply,Pi.add_apply];ring)
theorem massive_deriv (u:ℝ)(i:Fin n)(P:Pol n)(z:Cfg n)(r:ℝ):
    HasDerivAt (fun v=>ev u (Function.update z i v) P) (ev u (Function.update z i r) (shift i P)) r:=by
  induction P using MvPolynomial.induction_on with
  | C a=>
    change HasDerivAt _ (ev _ _ (shift i (algebraMap ℝ (Pol n) a))) r
    rw [Derivation.map_algebraMap,map_zero];simpa [ev] using hasDerivAt_const r a
  | add a b ha hb=>convert ha.add hb using 1 <;>simp [map_add,Pi.add_apply] <;>rfl
  | mul_X a j ha=>
    have hh:=ha.mul (massive_var_deriv u i j z r)
    convert hh using 1 <;>simp only [ev,map_mul,Pi.mul_apply,Derivation.leibniz,map_add,smul_eq_mul,aeval_X] <;>first |rfl|ring
def pairLog (u x:ℝ):ℝ:=log (cosh (x+u))+log (cosh (x-u))-2*log (cosh x)
lemma corr_log (u x:ℝ):MassGas.RealMass.corr u (2*x)=pairLog u x:=by
  have hc:cosh (x+u)*cosh (x-u)=cosh x^2+sinh u^2:=by
    rw [cosh_add,cosh_sub];linear_combination (cosh x)^2*(cosh_sq_sub_sinh_sq u)+(sinh u)^2*(cosh_sq_sub_sinh_sq x)
  rw [pairLog,←log_mul (cosh_pos _).ne' (cosh_pos _).ne',hc,←show log (cosh x^2)=2*log (cosh x) by rw [log_pow];norm_num,
    ←log_div (by positivity:(cosh x^2+sinh u^2)≠0) (by positivity:(cosh x^2)≠0)]
  unfold MassGas.RealMass.corr MassGas.Mirror.h;congr 1;rw [show 2*x/2=x by ring];field_simp <;>ring
def pairSlope (u x:ℝ):ℝ:=tanh (x+u)+tanh (x-u)-2*tanh x
lemma logC (x:ℝ):HasDerivAt (fun t:ℝ=>log (cosh t)) (tanh x) x:=by
  simpa [tanh_eq_sinh_div_cosh] using (hasDerivAt_cosh x).log (cosh_pos x).ne'
lemma deriv_pair (u x:ℝ):HasDerivAt (pairLog u) (pairSlope u x) x:=by
  convert (((logC (x+u)).comp x ((hasDerivAt_id x).add_const u)).add ((logC (x-u)).comp x ((hasDerivAt_id x).sub_const u))).sub ((logC x).const_mul 2) using 1 <;>first |rfl | (simp [pairSlope] <;>ring)
def energyMass (u:ℝ)(z:Cfg n):ℝ:=MassGas.RealMass.delta u (1:ℝ) ((2:ℝ) • z)
lemma energy_expand (u:ℝ)(z:Cfg n):energyMass u z=(n:ℝ)*log (cosh u)+QuantumGas.pairSum (fun i j=>pairLog u (z i-z j)):=by
  unfold energyMass MassGas.RealMass.delta;congr 1;apply congrArg QuantumGas.pairSum;funext i j
  simp only [Pi.smul_apply,smul_eq_mul,div_one,←mul_sub,corr_log]
lemma slope_swap (u x:ℝ):pairSlope u (-x)= -pairSlope u x:=by
  simp only [pairSlope,show -x+u= -(x-u) by ring,show -x-u= -(x+u) by ring,tanh_neg];ring
lemma pair_rows (i:Fin n)(g:Fin n→Fin n→ℝ)(hg:∀a b,g b a= -g a b):
    (∑a:Fin n,∑b∈univ.filter (a<·),(d i a-d i b)*g a b)=row g i:=by
  have v(a b:Fin n):(if a<b then (d i a-d i b)*g a b else 0)=
       d i a*(if a<b then g a b else 0)-d i b*(if a<b then g a b else 0):=by split_ifs <;>ring
  have dels(a:Fin n)(f:Fin n→ℝ):(∑b,d a b*f b)=f a:=by classical simp [d,ite_mul]
  simp only [sum_filter,v,Finset.sum_sub_distrib,←Finset.mul_sum,dels]
  rw [←sum_sub_distrib];apply sum_congr rfl;intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.not_gt]
  · subst j;have e:=hg i i;simp;linarith
  · simp [h,h.not_gt,hg j i]
lemma dmass (u:ℝ)(i:Fin n)(z:Cfg n)(r:ℝ):HasDerivAt (fun v=>energyMass u (Function.update z i v))
    (-(correction u (Function.update z i r) i)) r:=by
  let W:=Function.update z i r
  have h(a b:Fin n):HasDerivAt (fun v=>pairLog u (Function.update z i v a-Function.update z i v b)) ((d i a-d i b)*pairSlope u (W a-W b)) r:=by
    convert (deriv_pair u (W a-W b)).comp r ((coordinate i a z r).sub (coordinate i b z r)) using 1 <;>first|rfl|ring
  have hc:HasDerivAt (fun _:ℝ=>(n:ℝ)*log (cosh u)) 0 r:=hasDerivAt_const .. 
  have derivative:=hc.add (HasDerivAt.fun_sum (u:=univ) fun a _=>HasDerivAt.fun_sum (u:=univ.filter (a<·)) fun b _=>h a b)
  simp_rw [energy_expand];convert derivative using 1
  · funext v;simp only [Pi.add_apply,QuantumGas.pairSum]
  change -(correction u W i)=0+∑a:Fin n,∑b∈univ.filter (a<·),(d i a-d i b)*pairSlope u (W a-W b)
  rw [zero_add,pair_rows i (fun a b=>pairSlope u (W a-W b)) (fun a b=>by rw [show W b-W a= -(W a-W b) by ring,slope_swap])]
  unfold correction row;rw [Finset.mul_sum,←sum_sub_distrib,←sum_neg_distrib];apply sum_congr rfl;intro j _
  simp only [pairSlope,skewEdge,tij,show W j-W i+u= -(W i-W j-u) by ring,tanh_neg];ring
#print axioms dmass

end
end AdS4CFT3.M2MassiveRadial

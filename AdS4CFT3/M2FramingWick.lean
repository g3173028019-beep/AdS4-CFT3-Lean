import AdS4CFT3.M2GasCenterShift
/-! # Ordered adjoint/fundamental microscopic Wick kernel, and its uniform-shift heat equation
In units ℏ=2, the frame contractions are IJ=−1+t and JI=1+t. Thus [J,I]=2;
both derivatives along the negative common shift equal −sech². The lower index I has weight −x, whereas J has weight +x. The underlying
localization/1d prescription is DPY, arXiv:1610.00740, (5.22), (6.3)–(6.4). -/
namespace AdS4CFT3.M2FramingWick
noncomputable section
open Finset MvPolynomial M2GasLoopIBP M2GasLoopIntegral M2GasCenterShift GaussianWickQuadratic
open scoped BigOperators
variable {n:ℕ}
inductive Letter (n:ℕ) where
| adj (i j:Fin n) (y:Bool) | I (i:Fin n) | J (i:Fin n)
deriving DecidableEq
open Letter
def mate:Letter n→Letter n
| .adj i j q=>.adj j i (!q) | .I i=>.J i | .J i=>.I i
def bias:Letter n→Pol n
| .adj i j false=>1+edgeP i j | .adj i j true=>edgeP j i-1
| .I i=> -(1-nodeP i) | .J i=>1+nodeP i
def coeff (a b:Letter n):Pol n:=if b=mate a then bias a else 0
abbrev Vars (n:ℕ):=M2GasLoopIBP.Slot n⊕Letter n
abbrev A (n:ℕ):=MvPolynomial (Vars n) ℝ
def up:Pol n→ₐ[ℝ] A n:=rename Sum.inl
def down:A n→ₐ[ℝ] Pol n:=aeval (Sum.elim X (fun _=>0))
def src (a:Letter n):A n:=X (.inr a)
abbrev ds (a:Letter n):Derivation ℝ (A n) (A n):=pderiv (.inr a)
def L (a:Letter n) (u:A n):A n:=src a*u+up (bias a)*ds (mate a) u
def symbol:List (Letter n)→A n | []=>1 | a::w=>L a (symbol w)
def W (w:List (Letter n)):Pol n:=down (symbol w)
@[simp] lemma down_up (p:Pol n):down (up p)=p:=by rw [down,up,aeval_rename];exact aeval_X_left_apply p
@[simp] lemma down_src (a:Letter n):down (src a)=0:=by simp [down,src]
@[simp] lemma src_up (a:Letter n) (p:Pol n):ds a (up p)=0:=by
  induction p using MvPolynomial.induction_on with
  | C v=>simp [up]
  | add u v hu hv=>simp [hu,hv]
  | mul_X u j hu=>simp only [map_mul,Derivation.leibniz,hu,smul_zero,add_zero];simp [up,pderiv_X_of_ne]
lemma src_src (a b:Letter n):ds a (src b)=if a=b then 1 else 0:=by classical by_cases h:a=b <;>simp_all [src,pderiv_X_of_ne,Ne.symm]
def oppShift (n:ℕ):Derivation ℝ (Pol n) (Pol n):= -(shiftAll n)
lemma opp_node (i:Fin n):oppShift n (nodeP i)= -(1-(nodeP i)^2):=by simp [oppShift,M2GasCenterShift.shift_node]
lemma opp_edge (i j:Fin n):oppShift n (edgeP i j)=0:=by simp [oppShift,M2GasCenterShift.shift_edge]
def D:Derivation ℝ (A n) (A n):=mkDerivation ℝ (Sum.elim (fun u=>up (oppShift n (X u))) (fun _=>0))
@[simp] lemma D_X (a:Vars n):D (X a)=Sum.elim (fun u=>up (oppShift n (X u))) (fun _=>0) a:=mkDerivation_X _ _ _
@[simp] lemma D_src (a:Letter n):D (src a)=0:=by simp [src]
@[simp] lemma D_up (p:Pol n):D (up p)=up (oppShift n p):=by
  induction p using MvPolynomial.induction_on with
  | C v=>have h₁:D (C v:A n)=0:=D.map_algebraMap v
         have h₂:oppShift n (C v)=0:=(oppShift n).map_algebraMap v
         simp [up,h₁,h₂]
  | add u v hu hv=>simp [hu,hv]
  | mul_X u j hu=>simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,hu];simp [up]
lemma down_D (u:A n):down (D u)=oppShift n (down u):=by
  induction u using MvPolynomial.induction_on with
  | C v=>have h₁:D (C v:A n)=0:=D.map_algebraMap v
         have h₂:oppShift n (C v)=0:=(oppShift n).map_algebraMap v
         simp [h₁,down,h₂,algebraMap_eq]
  | add u v hu hv=>simp [hu,hv]
  | mul_X u j hu=>
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,hu,D_X]
    cases j <;>simp only [Sum.elim_inl,Sum.elim_inr,down_up,map_zero,show ∀v:Vars n,down (X v)=Sum.elim X (fun _=>0) v from fun v=>aeval_X _ v,zero_mul,mul_zero] <;>simp
lemma D_comm (a:Letter n) (u:A n):ds a (D u)=D (ds a u):=by
  have c(v:ℝ):D (C v:A n)=0:=D.map_algebraMap v
  have gent(v:Vars n):ds a (D (X v))=D (ds a (X v)):=by
    cases v with
    | inl j=>rw [D_X];simp [pderiv_X_of_ne]
    | inr b=>change ds a (D (src b))=D (ds a (src b));rw [D_src,src_src];split_ifs <;>simp
  induction u using MvPolynomial.induction_on with
  | C v=>simp [c]
  | add u v hu hv=>simp [hu,hv]
  | mul_X u j hu=>simp only [Derivation.leibniz,smul_eq_mul,map_add,hu,gent];ring
def sqs (i:Fin n):Pol n:=1-(nodeP i)^2
def second (i:Fin n) (u:A n):A n:=ds (I i) (ds (J i) u)
def heat (u:A n):A n:=∑i:Fin n,up (sqs i)*second i u
lemma heat_add (u v:A n):heat (u+v)=heat u+heat v:=by simp [heat,second,mul_add,sum_add_distrib]
lemma heat_up (p:Pol n) (u:A n):heat (up p*u)=up p*heat u:=by simp [heat,second,Derivation.leibniz,smul_eq_mul,Finset.mul_sum,mul_left_comm]
lemma heat_comm (a:Letter n) (u:A n):heat (ds a u)=ds a (heat u):=by
  have sw(c d:Letter n)(v:A n):ds c (ds d v)=ds d (ds c v):=pderiv_comm _ _ _
  have e(i:Fin n):second i (ds a u)=ds a (second i u):=by unfold second;rw [sw (J i) a,sw (I i) a]
  simp [heat,e,Derivation.leibniz,smul_eq_mul]
def extra (a:Letter n) (u:A n):A n:=match a with
| adj _ _ _=>0 | I i=>up (sqs i)*ds (J i) u | J i=>up (sqs i)*ds (I i) u
lemma second_src (i:Fin n) (a:Letter n) (u:A n):second i (src a*u)=
    src a*second i u+(if I i=a then ds (J i) u else 0)+(if J i=a then ds (I i) u else 0):=by
  by_cases hi:I i=a <;>by_cases hj:J i=a <;>simp [second,Derivation.leibniz,smul_eq_mul,src_src,hi,hj] <;>ring
lemma heat_src (a:Letter n) (u:A n):heat (src a*u)=src a*heat u+extra a u:=by
  simp only [heat,second_src,mul_add,sum_add_distrib]
  have eq(i:Fin n):up (sqs i)*(src a*second i u)=src a*(up (sqs i)*second i u):=by ring
  simp only [eq,←mul_sum]
  cases a <;>simp [extra,mul_ite]
lemma biasD (a:Letter n) (u:A n):up (oppShift n (bias a))*ds (mate a) u= -extra a u:=by
  cases a with
  | adj i j b=>cases b <;>simp [bias,opp_edge,extra]
  | I i=>simp [bias,opp_node,extra,sqs,mate] <;>ring
  | J i=>simp [bias,opp_node,extra,sqs,mate] <;>ring
lemma heat_L (a:Letter n) (u:A n):D (L a u)+heat (L a u)=L a (D u+heat u):=by
  simp only [L,map_add,Derivation.leibniz,smul_eq_mul,D_src,mul_zero,add_zero,D_up,heat_add,heat_src,heat_up,heat_comm,D_comm]
  linear_combination (biasD a u)
theorem heat_word (w:List (Letter n)):D (symbol w)+heat (symbol w)=0:=by
  induction w with
  | nil=>simp [symbol,heat,second]
  | cons a w ih=>rw [symbol,heat_L,ih];simp [L]
lemma endpoint_symbol (i:Fin n) (u:A n):down (L (I i) (L (J i) u))=
    -(1-nodeP i)*down u-sqs i*down (second i u):=by
  have eq:ds (J i) (ds (I i) u)=second i u:=pderiv_comm _ _ _
  simp [L,mate,bias,Derivation.leibniz,smul_eq_mul,src_src,eq,sqs];ring
/-- Uniform parameter variation inserts the actual ordered fundamental number operator,
including the normal-ordering and determinant-score terms. This is local in eigenvalues. -/
theorem number_word (w:List (Letter n)):(∑i:Fin n,W (I i::J i::w))=
    oppShift n (W w)-(C (n:ℝ)-body n)*W w:=by
  have e(i:Fin n):W (I i::J i::w)= -(1-nodeP i)*W w-sqs i*down (second i (symbol w)):=endpoint_symbol i (symbol w)
  have h:=congrArg (down (n:=n)) (heat_word w)
  simp only [map_add,down_D,heat,map_sum,map_mul,down_up,map_zero] at h
  simp only [e,sum_sub_distrib,←sum_mul,sum_neg_distrib,sum_add_distrib,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  change -(↑n-body n)*W w-_=_
  rw [show (C (n:ℝ):Pol n)=(n:Pol n) by simp];unfold W;linear_combination -h
#print axioms number_word
def ann (a:Letter n) (u:A n):A n:=up (bias a)*ds (mate a) u
lemma ann_L (a b:Letter n) (u:A n):ann a (L b u)=up (coeff a b)*u+L b (ann a u):=by
  have sw:ds (mate a) (ds (mate b) u)=ds (mate b) (ds (mate a) u):=pderiv_comm _ _ _
  simp only [ann,L,map_add,Derivation.leibniz,src_src,src_up,smul_eq_mul,mul_zero,add_zero,sw]
  by_cases h:b=mate a
  · rw [coeff,if_pos h,if_pos h.symm];ring
  · rw [coeff,if_neg h,if_neg (Ne.symm h),map_zero];ring
def addL (a:Letter n):A n→+A n where
  toFun:=L a
  map_zero':=by simp [L]
  map_add' u v:=by simp [L,mul_add];ring
lemma L_sum {α:Type*} (a:Letter n)(r:List α)(f:α→A n):L a (r.map f).sum=(r.map (fun q=>L a (f q))).sum:=by
  change addL a _=_;rw [map_list_sum,List.map_map];rfl
lemma L_scale (a:Letter n) (p:Pol n) (u:A n):L a (up p*u)=up p*L a u:=by simp [L,Derivation.leibniz,smul_eq_mul];ring
lemma ann_word (a:Letter n) (w:List (Letter n)):
    ann a (symbol w)=((removeOne w).map (fun r=>up (coeff a r.1)*symbol r.2)).sum:=by
  induction w with
  | nil=>simp [symbol,ann,removeOne]
  | cons b w ih=>rw [symbol,ann_L,ih,L_sum];simp [removeOne,List.map_map,Function.comp_def,symbol,L_scale]
lemma W_cons (a:Letter n) (w:List (Letter n)):W (a::w)=((removeOne w).map (fun r=>coeff a r.1*W r.2)).sum:=by
  change down (src a*symbol w+ann a (symbol w))=_
  rw [ann_word,map_add,map_mul,down_src,zero_mul,zero_add,map_list_sum];simp [List.map_map,Function.comp_def,W]
def kernel (z:M2GasLoopAlgebra.Cfg n):Matrix (Letter n) (Letter n) ℝ:=fun a b=>atPoint z (coeff a b)
def actual (z:M2GasLoopAlgebra.Cfg n) (w:List (Letter n)):ℝ:=
  if w.length%2=0 then labeledMoment (kernel z) (w.length/2) w else 0
lemma actual_cons (z:M2GasLoopAlgebra.Cfg n) (a:Letter n) (w:List (Letter n)):
    actual z (a::w)=((removeOne w).map (fun r=>kernel z a r.1*actual z r.2)).sum:=by
  cases w with
  | nil=>simp [actual,removeOne]
  | cons b l=>
    have len(r:Letter n×List (Letter n))(hr:r∈removeOne (b::l)):r.2.length=l.length:=by
      have hh:=M2CenterFactor.removeLen _ hr;simp only [List.length_cons] at hh;omega
    simp only [actual,List.length_cons]
    by_cases he:l.length%2=0
    · rw [if_pos (by omega),show (l.length+1+1)/2=l.length/2+1 by omega,labeledMoment]
      apply congrArg List.sum;apply List.map_congr_left;intro r hr;rw [len r hr,if_pos he]
    · rw [if_neg (by omega)]
      have eq:((removeOne (b::l)).map (fun r=>kernel z a r.1*(if r.2.length%2=0 then labeledMoment (kernel z) (r.2.length/2) r.2 else 0))).sum=
          ((removeOne (b::l)).map (fun _=> (0:ℝ))).sum:=by
        apply congrArg List.sum;apply List.map_congr_left;intro r hr;simp [len r hr,he]
      rw [eq];simp
/-- Agreement with an independently defined literal labeled ordered Wick sum. -/
theorem actual_eq (z:M2GasLoopAlgebra.Cfg n)(w:List (Letter n)):actual z w=atPoint z (W w):=by
  generalize hn:w.length=m
  induction m using Nat.strong_induction_on generalizing w with
  | ind m ih=>
    cases w with
    | nil=>simp [actual,labeledMoment,W,symbol]
    | cons a w=>
      rw [actual_cons,W_cons,map_list_sum,List.map_map]
      apply congrArg List.sum;apply List.map_congr_left;intro r hr
      have len:=M2CenterFactor.removeLen _ hr
      rw [ih r.2.length (by simp only [List.length_cons] at hn;omega) r.2 rfl];simp [kernel]
#print axioms actual_eq
abbrev Adjoint (n:ℕ):=(Fin n×Fin n)×Bool
def emit(a:Adjoint n):Letter n:=adj a.1.1 a.1.2 a.2
def original(a:Adjoint n):M2MatrixWard.Field n:=M2MatrixWard.field (if a.2 then M2FiniteCenter.e1 else M2FiniteCenter.e0) a.1
lemma restrict_edge (z:M2GasLoopAlgebra.Cfg n) (a b:Adjoint n):
    kernel (M2AllRankColor.scale z) (emit a) (emit b)=M2MatrixWard.edge z (original a) (original b):=by
  rcases a with ⟨⟨i,j⟩,r⟩;rcases b with ⟨⟨k,l⟩,s⟩
  have flip:Real.tanh (Real.pi*z j-Real.pi*z i)= -Real.tanh (Real.pi*z i-Real.pi*z j):=by rw [show Real.pi*z j-Real.pi*z i= -(Real.pi*z i-Real.pi*z j) by ring,Real.tanh_neg]
  by_cases h₁:k=j <;>by_cases h₂:l=i <;>cases r <;>cases s <;>
    simp [kernel,coeff,bias,mate,emit,original,M2MatrixWard.edge,M2MatrixWard.field,M2MatrixWard.K,
      M2FiniteCenter.e0,M2FiniteCenter.e1,MesonPolarization.skew,M2GasLoopAlgebra.tij,M2AllRankColor.scale,M2RankTwoMoments.H,h₁,h₂,mul_sub,flip] <;>ring
lemma restrict_pairings (z:M2GasLoopAlgebra.Cfg n) (m:ℕ) (w:List (Adjoint n)):
    labeledMoment (kernel (M2AllRankColor.scale z)) m (w.map emit)=labeledMoment (M2MatrixWard.forward z) m (w.map original):=by
  induction m generalizing w with
  | zero=>cases w <;>rfl
  | succ m ih=>
    cases w with
    | nil=>rfl
    | cons a l=>
      simp only [List.map_cons,labeledMoment,M2OrderedWickProgram.remove_map,List.map_map,Function.comp_apply]
      apply congrArg List.sum;apply List.map_congr_left;intro r _
      dsimp only [Function.comp_apply];rw [restrict_edge,ih];rfl
/-- With no framing letters this is exactly the pre-existing all-rank ABJM mirror
adjoint ordered contraction, in its original π σ coordinates, not a second convention. -/
theorem adjoint_restriction (z:M2GasLoopAlgebra.Cfg n) (w:List (Adjoint n)):
    actual (M2AllRankColor.scale z) (w.map emit)=M2MatrixWard.micro z (w.map original):=by
  simp only [actual,M2MatrixWard.micro,List.length_map,restrict_pairings]
#print axioms adjoint_restriction

end
end AdS4CFT3.M2FramingWick

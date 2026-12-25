import AdS4CFT3.M2GaugeDiagonal
/-! # Offdiagonal, Cartan-weighted KMS for all framed matrix moment components and test words -/
namespace AdS4CFT3.M2FramedKMS
noncomputable section
open Finset MvPolynomial Real M2GasLoopAlgebra M2GasLoopIBP M2GasLoopIntegral M2FramingWick M2CentralWard M2GaugeDiagonal
open M2FramingWick.Letter
open scoped BigOperators
variable {n:ℕ}
lemma mate_mate (a:Letter n):mate (mate a)=a:=by cases a <;>simp [mate]
def right (a:Letter n)(u:A n):A n:=src a*u+up (bias (mate a))*ds (mate a) u
lemma right_left (a b:Letter n)(u:A n):right a (L b u)=L b (right a u):=by
  have h:ds (mate a) (ds (mate b) u)=ds (mate b) (ds (mate a) u):=pderiv_comm _ _ _
  by_cases e:mate a=b
  · subst b;simp only [right,L,map_add,Derivation.leibniz,src_up,src_src,mate_mate,if_true,smul_eq_mul,
                mul_one,mul_zero,add_zero];rw [show ds (mate a) (ds a u)=ds a (ds (mate a) u) from pderiv_comm _ _ _];ring
  · have f:mate b≠a:=by intro f;apply e;rw [←f,mate_mate]
    simp only [right,L,map_add,Derivation.leibniz,src_up,src_src,e,f,if_false,smul_eq_mul,mul_zero,add_zero,h];ring
lemma right_word (a:Letter n)(w:List (Letter n)):right a (symbol w)=symbol (w++[a]):=by
  induction w with
  | nil=>simp [symbol,right,L]
  | cons b w ih=>rw [symbol,right_left,ih];rfl
def root (z:Cfg n):Letter n→ℝ | adj i j _=>z i-z j | I i=> -(z i) | J i=>z i
def arg (z:Cfg n):Pair n→ℝ | .inl i=>z i | .inr (i,j)=>z i-z j
lemma root_pos (z:Cfg n)(p:Pair n):root z (pos p)=arg z p:=by rcases p with i|⟨i,j⟩ <;>rfl
lemma root_neg (z:Cfg n)(p:Pair n):root z (neg p)= -arg z p:=by rcases p with i|⟨i,j⟩ <;>simp [neg,root,arg] <;>ring
lemma node_eval (z:Cfg n)(p:Pair n):atPoint z (X p)=tanh (arg z p):=by
  rcases p with i|⟨i,j⟩
  · exact at_node z i
  · exact at_edge z i j
lemma ebal(x:ℝ):tanh x-1= -exp (-(2*x))*(1+tanh x):=by
  have he(y:ℝ):1+tanh y=exp y/cosh y:=by rw [tanh_eq_sinh_div_cosh];field_simp [(cosh_pos y).ne'];rw [cosh_eq,sinh_eq];ring
  rw [show tanh x-1= -(1+tanh (-x)) by rw [tanh_neg];ring,he,he,cosh_neg,
    show -(2*x)=(-x)-x by ring,exp_sub];field_simp [exp_ne_zero,(cosh_pos _).ne']
lemma detailed (z:Cfg n)(a:Letter n):atPoint z (bias (mate a))= -exp (-(2*root z a))*atPoint z (bias a):=by
  rcases exhaustive a with ⟨s,rfl⟩|⟨s,rfl⟩
  · simp only [mate_pos,bias_pos,bias_neg,map_add,map_sub,map_one,root_pos,node_eval];exact ebal _
  · simp only [mate_neg,bias_pos,bias_neg,map_add,map_sub,map_one,root_neg,node_eval]
    rw [ebal,show -(2*(-arg z s))=2*arg z s by ring,exp_neg];field_simp [exp_ne_zero]
theorem cyclic (z:Cfg n)(a:Letter n)(w:List (Letter n)):
    atPoint z (W (w++[a]))= -exp (-(2*root z a))*atPoint z (W (a::w)):=by
  unfold W;rw [←right_word,symbol];simp only [right,L,map_add,map_mul,down_src,zero_mul,zero_add,down_up,detailed];ring
lemma two (z:Cfg n)(a b:Letter n)(w:List (Letter n)):
    atPoint z (W (w++[a,b]))=exp (-(2*(root z a+root z b)))*atPoint z (W (a::b::w)):=by
  rw [show w++[a,b]=(w++[a])++[b] by simp,cyclic,show b::(w++[a])=(b::w)++[a] by rfl,cyclic,
      show -(2*(root z a+root z b))= -(2*root z a)+ -(2*root z b) by ring,exp_add];ring
def muR (i j:Fin n)(w:List (Letter n)):Pol n:=(∑k:Fin n,(W (w++[adj i k false,adj k j true])-
    W (w++[adj k j false,adj i k true])))+W (w++[I j,J i])
theorem matrix_kms (z:Cfg n)(i j:Fin n)(w:List (Letter n)):
    atPoint z (muR i j w)=exp (-(2*(z i-z j)))*atPoint z (muW i j w):=by
  simp only [muR,muW,map_add,map_sum,map_sub,two,root,mul_add,mul_sub,Finset.mul_sum]
  ring_nf
#print axioms matrix_kms
end
end AdS4CFT3.M2FramedKMS

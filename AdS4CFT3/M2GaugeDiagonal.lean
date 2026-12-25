import AdS4CFT3.M2CentralWard
/-! # Every Cartan derivative as a true open quantum moment-map insertion -/
namespace AdS4CFT3.M2GaugeDiagonal
noncomputable section
open Finset MvPolynomial M2GasLoopIBP M2GasLoopIntegral M2FramingWick M2CentralWard
open M2FramingWick.Letter
open scoped BigOperators
variable {n:ℕ}
abbrev Pair (n:ℕ):=M2GasLoopIBP.Slot n
def pos:Pair n→Letter n | .inl i=>J i | .inr (i,j)=>adj i j false
def neg:Pair n→Letter n | .inl i=>I i | .inr (i,j)=>adj j i true
@[simp] lemma mate_pos (s:Pair n):mate (pos s)=neg s:=by rcases s with i|⟨i,j⟩ <;>rfl
@[simp] lemma mate_neg (s:Pair n):mate (neg s)=pos s:=by rcases s with i|⟨i,j⟩ <;>rfl
lemma bias_pos (s:Pair n):bias (pos s)=1+X s:=by rcases s with i|⟨i,j⟩ <;>rfl
lemma bias_neg (s:Pair n):bias (neg s)=X s-1:=by rcases s with i|⟨i,j⟩ <;>simp [neg,bias,edgeP,nodeP] <;>ring
lemma pos_ne_neg (s t:Pair n):pos s≠neg t:=by rcases s with i|⟨i,j⟩ <;>rcases t with k|⟨k,l⟩ <;>simp [pos,neg]
lemma pos_inj:Function.Injective (pos (n:=n)):=by rintro (i|⟨i,j⟩) (k|⟨k,l⟩) <;>simp [pos] <;>aesop
lemma neg_inj:Function.Injective (neg (n:=n)):=by rintro (i|⟨i,j⟩) (k|⟨k,l⟩) <;>simp [neg] <;>aesop
lemma exhaustive (a:Letter n):(∃s,pos s=a)∨(∃s,neg s=a):=by
  cases a with
  | I i=>exact .inr ⟨.inl i,rfl⟩ | J i=>exact .inl ⟨.inl i,rfl⟩
  | adj i j b=>cases b
               · exact .inl ⟨.inr (i,j),rfl⟩
               · exact .inr ⟨.inr (j,i),rfl⟩
abbrev dp (s:Pair n):Derivation ℝ (A n) (A n):=pderiv (.inl s)
def lap (s:Pair n) (u:A n):A n:=ds (pos s) (ds (neg s) u)
lemma dp_up (s:Pair n) (p:Pol n):dp s (up p)=up (pderiv s p):=pderiv_rename Sum.inl_injective _ _
lemma dp_down (s:Pair n) (u:A n):down (dp s u)=pderiv s (down u):=by
  have h:=aeval_sumElim_pderiv_inl u (fun _:Letter n=>(0:ℝ)) s
  simpa [down,Function.comp_def] using h
lemma dp_src (s:Pair n)(a:Letter n):dp s (src a)=0:=pderiv_X_of_ne (by simp)
lemma lap_L (s:Pair n)(a:Letter n)(u:A n):lap s (L a u)-L a (lap s u)=
    (if pos s=a then ds (neg s) u else 0)+(if neg s=a then ds (pos s) u else 0):=by
  have c(x y:Letter n)(v:A n):ds x (ds y v)=ds y (ds x v):=pderiv_comm _ _ _
  have cm:ds (pos s) (ds (neg s) (ds (mate a) u))=ds (mate a) (lap s u):=by unfold lap;rw [c (neg s) (mate a),c (pos s) (mate a)]
  by_cases hp:pos s=a <;>by_cases hm:neg s=a <;>simp only [lap,L,Derivation.leibniz,map_add,smul_eq_mul,src_up,src_src,cm] <;>simp [hp,hm,lap] <;>ring
lemma dp_L (s:Pair n)(a:Letter n)(u:A n):dp s (L a u)-L a (dp s u)=
    up (pderiv s (bias a))*ds (mate a) u:=by
  have cm:dp s (ds (mate a) u)=ds (mate a) (dp s u):=pderiv_comm _ _ _
  simp [L,Derivation.leibniz,dp_src,dp_up,smul_eq_mul,cm];ring
lemma ident (s:Pair n)(a:Letter n)(u:A n):
    up (pderiv s (bias a))*ds (mate a) u=(if pos s=a then ds (neg s) u else 0)+(if neg s=a then ds (pos s) u else 0):=by
  rcases exhaustive a with ⟨t,rfl⟩|⟨t,rfl⟩ <;>by_cases h:s=t
  · subst t;simp [bias_pos,Ne.symm (pos_ne_neg s s)]
  · simp [bias_pos,pos_inj.eq_iff,Ne.symm (pos_ne_neg t s),h,pderiv_X_of_ne (Ne.symm h)]
  · subst t;simp [bias_neg,pos_ne_neg]
  · simp [bias_neg,neg_inj.eq_iff,pos_ne_neg,h,pderiv_X_of_ne (Ne.symm h)]
/-- Independent oscillator-pair Schwinger heat equation; holds for every open word. -/
theorem heat_each (s:Pair n)(w:List (Letter n)):dp s (symbol w)=lap s (symbol w):=by
  induction w with
  | nil=>simp [symbol,lap]
  | cons a w ih=>
    rw [symbol];have d:=dp_L s a (symbol w);have l:=lap_L s a (symbol w);rw [ident,ih] at d;linear_combination d-l
lemma number (s:Pair n)(w:List (Letter n)):
    W (pos s::neg s::w)=(1+X s)*W w-(1-X s^2)*pderiv s (W w):=by
  have eq:ds (neg s) (ds (pos s) (symbol w))=lap s (symbol w):=pderiv_comm _ _ _
  have eq':down (lap s (symbol w))=pderiv s (W w):=by rw [←heat_each,dp_down];rfl
  change down (L (pos s) (L (neg s) (symbol w)))=_
  simp only [L,bias_pos,bias_neg,mate_pos,mate_neg,map_add,map_mul,down_src,zero_mul,zero_add,
    Derivation.leibniz,smul_eq_mul,src_up,src_src,if_true,eq,mul_one,mul_zero,add_zero,down_up,eq'];unfold W;ring
lemma reverse_number (s:Pair n)(w:List (Letter n)):
    W (neg s::pos s::w)=(X s-1)*W w-(1-X s^2)*pderiv s (W w):=by
  have eq:down (lap s (symbol w))=pderiv s (W w):=by rw [←heat_each,dp_down];rfl
  change down (L (neg s) (L (pos s) (symbol w)))=_
  simp only [L,bias_pos,bias_neg,mate_pos,mate_neg,map_add,map_mul,down_src,zero_mul,zero_add,
    Derivation.leibniz,smul_eq_mul,src_up,src_src,if_true,mul_one,mul_zero,add_zero,down_up,
    show ds (pos s) (ds (neg s) (symbol w))=lap s (symbol w) from rfl,eq];unfold W;ring
def covDer (s:Pair n):Derivation ℝ (Pol n) (Pol n):=(1-X s^2:Pol n) • pderiv s
lemma covX (s t:Pair n):covDer s (X t)=if s=t then 1-X t^2 else 0:=by
  by_cases h:s=t
  · subst s;simp [covDer,Derivation.smul_apply]
  · simp [covDer,Derivation.smul_apply,h,pderiv_X_of_ne (Ne.symm h)]
def blockDer (i:Fin n):Derivation ℝ (Pol n) (Pol n):=covDer (.inl i)+
    ∑j:Fin n,(covDer (.inr (i,j))-covDer (.inr (j,i)))
lemma ds_sum {ι:Type*}(S:Finset ι)(f:ι→Derivation ℝ (Pol n) (Pol n))(p:Pol n):(∑i∈S,f i) p=∑i∈S,(f i) p:=by classical induction S using Finset.induction_on with | empty=>simp | insert a S h ih=>simp [h,ih]
lemma block_shift (i:Fin n):blockDer i=shift i:=by
  apply derivation_ext;intro s
  rw [shiftX];rcases s with a|⟨a,b⟩
  · simp [blockDer,covX,orient,d,apply_ite C,ite_mul]
  · have h₁:(∑j:Fin n,if (i,j)=(a,b) then (1-X (.inr (a,b))^2:Pol n) else 0)=if i=a then 1-X (.inr (a,b))^2 else 0:=by
      by_cases h:i=a <;>simp [h,Prod.mk.injEq]
    have h₂:(∑j:Fin n,if (j,i)=(a,b) then (1-X (.inr (a,b))^2:Pol n) else 0)=if i=b then 1-X (.inr (a,b))^2 else 0:=by
      by_cases h:i=b <;>simp [h,Prod.mk.injEq]
    simp only [blockDer,Derivation.add_apply,ds_sum,Derivation.sub_apply,covX,
      Sum.inl_ne_inr,if_false,zero_add,Sum.inr.injEq,sum_sub_distrib,h₁,h₂,orient]
    by_cases h:i=a <;>by_cases h':i=b <;>simp_all [d] <;>ring
def muW (i j:Fin n)(w:List (Letter n)):Pol n:=(∑k:Fin n,(W (adj i k false::adj k j true::w)-
    W (adj k j false::adj i k true::w)))+W (I j::J i::w)
def diagonalP (i:Fin n):Pol n:=nodeP i-1+(∑j:Fin n,(edgeP i j-edgeP j i))
theorem diag_word (i:Fin n)(w:List (Letter n)):
    muW i i w=diagonalP i*W w-shift i (W w):=by
  have a(j k:Fin n):W (adj j k false::adj k j true::w)=(1+edgeP j k)*W w-covDer (.inr (j,k)) (W w):=number (.inr (j,k)) w
  have b:W (I i::J i::w)=(nodeP i-1)*W w-covDer (.inl i) (W w):=reverse_number (.inl i) w
  have e(j:Fin n): (1+edgeP i j)*W w-covDer (.inr (i,j)) (W w)-((1+edgeP j i)*W w-covDer (.inr (j,i)) (W w))=
      (edgeP i j-edgeP j i)*W w-(covDer (.inr (i,j)) (W w)-covDer (.inr (j,i)) (W w)):=by ring
  simp only [muW,a,b,e,sum_sub_distrib,←sum_mul,←block_shift,blockDer,diagonalP,Derivation.add_apply,ds_sum,Derivation.sub_apply];ring
lemma at_diagP (z:M2GasLoopAlgebra.Cfg n) (i:Fin n):atPoint z (diagonalP i)=
    M2GasLoopAlgebra.t z i-1+2*M2GasLoopAlgebra.row (M2GasLoopAlgebra.tij z) i:=by
  simp only [diagonalP,map_add,map_sum,map_sub,map_one,at_node,at_edge]
  have e(j:Fin n):M2GasLoopAlgebra.tij z i j-M2GasLoopAlgebra.tij z j i=2*M2GasLoopAlgebra.tij z i j:=by rw [M2GasLoopAlgebra.Tswap z i j];ring
  simp [e,Finset.mul_sum,M2GasLoopAlgebra.row]
#print axioms heat_each
#print axioms diag_word

end
end AdS4CFT3.M2GaugeDiagonal

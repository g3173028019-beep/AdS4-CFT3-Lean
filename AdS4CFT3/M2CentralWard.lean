import AdS4CFT3.M2FramingWick
/-! # Microscopic full central quantum moment-map Ward family at all finite ranks
Parallel-transported colored words are gauge-fixed tests; the neutral singlet traces are
protected operator observables. No left-ideal identity is assumed. -/
namespace AdS4CFT3.M2CentralWard
noncomputable section
open Finset MeasureTheory MvPolynomial M2GasLoopAlgebra M2GasLoopIBP M2GasLoopIntegral M2GasCenterShift M2AllRankMomentMap M2FramingWick
open M2FramingWick.Letter
open scoped BigOperators
variable {n:ℕ}
def observed (w:List (Letter n)):ℝ:=(∫x:Cfg n,QuantumGas.minor 1 x*actual (half x) w)/M2MatrixWard.den n
theorem observed_eq (w:List (Letter n)):observed w=avgP n (W w):=by unfold observed;simp_rw [actual_eq];rfl
/-- Every mixed ordered word of arbitrary length is an allowed endpoint test of the central constraint. -/
theorem frame_ward (w:List (Letter n)):(∑i:Fin n,observed (I i::J i::w))= -(n:ℝ)*observed w:=by
  simp_rw [observed_eq];rw [←map_sum,number_word]
  have p:oppShift n (W w)-(C (n:ℝ)-body n)*W w= -(shiftAll n (W w)-body n*W w)-(n:ℝ) • (W w):=by
    simp [Algebra.smul_def,algebraMap_eq,oppShift];ring
  rw [p,map_sub,map_neg,central,map_smul];simp [smul_eq_mul]
def total (i j:Fin n) (w:List (Letter n)):ℝ:=
  (∑k:Fin n,(observed (adj i k false::adj k j true::w)-observed (adj k j false::adj i k true::w)))+observed (I j::J i::w)
theorem trace_ward (w:List (Letter n)):(∑i:Fin n,total i i w)= -(n:ℝ)*observed w:=by
  have h:(∑i:Fin n,∑k:Fin n,observed (adj i k false::adj k i true::w))=
      ∑i:Fin n,∑k:Fin n,observed (adj k i false::adj i k true::w):=sum_comm
  simp only [total,sum_add_distrib,sum_sub_distrib,h,sub_self,zero_add,frame_ward]
/-- Noncyclic jump in normal-ordered multiplication, before any true-measure average. -/
lemma swap (a b:Letter n) (u:A n):L a (L b u)-L b (L a u)=up (coeff a b-coeff b a)*u:=by
  have t (c d:Letter n):L c (L d u)=src c*L d u+up (coeff c d)*u+L d (ann c u):=by
    change src c*L d u+ann c (L d u)=_;rw [ann_L];ring
  have q (c d:Letter n):L d (ann c u)=src d*ann c u+up (bias d)*(up (bias c)*ds (mate d) (ds (mate c) u)):=by
    simp [L,ann,Derivation.leibniz,smul_eq_mul]
  have h:ds (mate b) (ds (mate a) u)=ds (mate a) (ds (mate b) u):=pderiv_comm _ _ _
  rw [t a b,t b a,q a b,q b a,h];simp only [L,ann,map_sub];ring
def frameE (u:A n):A n:=∑i:Fin n,L (I i) (L (J i) u)
def charge:Letter n→ℤ | adj _ _ _=>0 | I _=>1 | J _=> -1
def count (pre:List (Letter n)):ℤ:=(pre.map charge).sum
lemma frame_jump (c:Fin n) (a:Letter n):
    (coeff (J c) a-coeff a (J c))=(if a=I c then (2:Pol n) else 0)∧
    (coeff (I c) a-coeff a (I c))=(if a=J c then (-2:Pol n) else 0):=by
  cases a with
  | adj i j b=>simp [coeff,mate]
  | I i=>by_cases h:i=c <;>simp_all [coeff,mate,bias,eq_comm] <;>ring
  | J i=>by_cases h:i=c <;>simp_all [coeff,mate,bias,eq_comm] <;>ring
lemma L_add (a:Letter n)(u v:A n):L a (u+v)=L a u+L a v:=(addL a).map_add _ _
lemma L_finSum {ι:Type*} (a:Letter n) (s:Finset ι) (f:ι→A n):L a (∑j∈s,f j)=∑j∈s,L a (f j):=map_sum (addL a) _ _
lemma commuteE (a:Letter n) (u:A n):frameE (L a u)=L a (frameE u)+up (C (2*(charge a:ℝ)))*L a u:=by
  have step (c:Fin n):L (I c) (L (J c) (L a u))=L a (L (I c) (L (J c) u))+
        up (coeff (J c) a-coeff a (J c))*L (I c) u+up (coeff (I c) a-coeff a (I c))*L (J c) u:=by
    have h:=swap (J c) a u;have k:=swap (I c) a (L (J c) u)
    have h':L (J c) (L a u)=L a (L (J c) u)+up (coeff (J c) a-coeff a (J c))*u:=by linear_combination h
    rw [h',L_add,L_scale];linear_combination k
  simp only [frameE,step,sum_add_distrib,L_finSum,(frame_jump _ _).1,(frame_jump _ _).2]
  have h2:up (2:Pol n)=C (2:ℝ):=by rw [show (2:Pol n)=1+1 by norm_num,show (2:ℝ)=1+1 by norm_num];simp
  cases a <;>simp [apply_ite up,ite_mul,charge,h2]
def act:List (Letter n)→A n→A n | [],u=>u | a::w,u=>L a (act w u)
lemma symbol_act (pre post:List (Letter n)):symbol (pre++post)=act pre (symbol post):=by induction pre <;>simp [*,symbol,act]
lemma act_add (pre:List (Letter n))(u v:A n):act pre (u+v)=act pre u+act pre v:=by induction pre <;>simp [*,act,L_add]
lemma act_scale (pre:List (Letter n))(p:Pol n)(u:A n):act pre (up p*u)=up p*act pre u:=by induction pre <;>simp [*,act,L_scale]
lemma act_sum {ι:Type*} (pre:List (Letter n)) (s:Finset ι)(f:ι→A n):act pre (∑i∈s,f i)=∑i∈s,act pre (f i):=by induction pre <;>simp [*,act,L_finSum]
lemma E_pass (pre:List (Letter n)) (u:A n):frameE (act pre u)=act pre (frameE u)+
    up (C (2*(count pre:ℝ)))*act pre u:=by
  induction pre with
  | nil=>simp [count,act]
  | cons a w ih=>
    simp only [act,commuteE,ih,L_add,L_scale,count,List.map_cons,List.sum_cons,Int.cast_add,mul_add,map_add];ring
lemma poly_placed (pre post:List (Letter n)):
    (∑i:Fin n,W (pre++(I i::J i::post)))=(∑i:Fin n,W (I i::J i::(pre++post)))-C (2*(count pre:ℝ))*W (pre++post):=by
  have h:=congrArg (down (n:=n)) (E_pass pre (symbol post))
  simp only [map_add,map_mul,down_up,frameE,map_sum,act_sum] at h
  simp only [W,symbol_act,symbol]
  rw [map_mul];linear_combination -h
lemma avgC (p:Pol n)(r:ℝ):avgP n (C r*p)=r*avgP n p:=by
  rw [show C r*p=r • p by simp [Algebra.smul_def,algebraMap_eq],map_smul,smul_eq_mul]
/-- The *actual* correlator with the central constraint at any ordered position. A charged
prefix picks up precisely the Weyl jump 2q, while a neutral prefix sees the same −N
at every position. Includes gauge-fixed test words as well as neutral gauge singlets. -/
theorem placed (pre post:List (Letter n)):
    (∑i:Fin n,observed (pre++(I i::J i::post)))= (-(n:ℝ)-2*(count pre:ℝ))*observed (pre++post):=by
  have h:=frame_ward (pre++post)
  simp only [observed_eq,←map_sum] at h ⊢
  rw [poly_placed,map_sub,avgC,h];ring
theorem neutral (pre post:List (Letter n)) (h:count pre=0):
    (∑i:Fin n,observed (pre++(I i::J i::post)))= -(n:ℝ)*observed (pre++post):=by simp [placed,h]
#print axioms trace_ward
#print axioms placed

end
end AdS4CFT3.M2CentralWard

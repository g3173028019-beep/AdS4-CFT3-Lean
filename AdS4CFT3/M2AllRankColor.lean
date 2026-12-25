import AdS4CFT3.M2GasLoopAlgebra
/-! # Exact finite-N adjoint color-moment census at fixed eigenvalues -/
namespace AdS4CFT3.M2AllRankColor
noncomputable section
open M2MatrixWard M2FiniteCenter M2GasLoopAlgebra MesonPolarization GaussianWickQuadratic Real Finset
open scoped BigOperators
variable {n:ℕ}
def O (z:Cfg n) (a b:Color n):Op n:=M z e0 a*M z e1 b
def mu (z:Cfg n):Mat n:=fun i j=>∑k,(O z (i,k) (k,j)-O z (k,j) (i,k))
def C2 (z:Cfg n):Op n:=((mu z)^2).trace
def U (z:Cfg n) (a:Color n):ℝ:=1+M2RankTwoMoments.H (z a.1-z a.2)
def D (u:Color n→ℝ) (a b:Color n):ℝ:=if b=a.swap then u a else 0
def W (u:Color n→ℝ) (a b c e:Color n):ℝ:=D u a b*D u c e-D u a e*D u b c
lemma xx (z:Cfg n) (a b:Color n):edge z (field e0 a) (field e0 b)=0:=by simp [edge,field,e0,skew]
lemma yy (z:Cfg n) (a b:Color n):edge z (field e1 a) (field e1 b)=0:=by simp [edge,field,e1,skew]
lemma xy (z:Cfg n) (a b:Color n):edge z (field e0 a) (field e1 b)=D (U z) a b:=by simp [edge,field,e0,e1,skew,D,K,U,Prod.swap]
lemma yx (z:Cfg n) (a b:Color n):edge z (field e1 a) (field e0 b)= -D (U z) a b:=by
  by_cases he:b=(a.2,a.1) <;>simp [edge,field,e0,e1,skew,D,K,U,Prod.swap,he]
lemma wick (z:Cfg n) (a b c e:Color n):vacuum (O z a b*O z c e)=W (U z) a b c e:=by
  let w:List (Field n):=[field e0 a,field e1 b,field e0 c,field e1 e]
  have hh:O z a b*O z c e=wop z w:=by simp [O,M,w,wop,mul_assoc]
  rw [hh,vac_word];dsimp only [w]
  simp only [micro,List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,if_true,
    labeledMoment,removeOne,List.map_nil,List.map_cons,List.sum_nil,List.sum_cons,forward,xx,yy,xy,yx]
  unfold W;ring
def block (u:Color n→ℝ) (i j k l:Fin n):ℝ:=
    (W u (i,k) (k,j) (j,l) (l,i)-W u (k,j) (i,k) (j,l) (l,i))-
    (W u (i,k) (k,j) (l,i) (j,l)-W u (k,j) (i,k) (l,i) (j,l))
def enum (u:Color n→ℝ):ℝ:=∑i,∑j,∑l,∑k,block u i j k l
theorem entry_census (z:Cfg n):vacuum (C2 z)=enum (U z):=by
  simp only [C2,sq,Matrix.trace,Matrix.diag,Matrix.mul_apply,mu,Finset.sum_mul,Finset.mul_sum,map_sum,enum,block]
  simp only [sub_mul,mul_sub,map_sub,wick]
def dlt (a b:Fin n):ℝ:=if a=b then 1 else 0
lemma resolved (u:Color n→ℝ) (i j k l:Fin n):block u i j k l=
    dlt i j*(u (i,k)-u (k,i))*(u (j,l)-u (l,j))-2*dlt k l*(u (i,k)*u (k,j))+
    2*dlt i j*dlt j k*dlt k l*u (i,i)^2:=by
  by_cases a:i=j <;>by_cases b:i=k <;>by_cases c:i=l <;>by_cases d:j=k <;>by_cases e:j=l <;>by_cases f:k=l <;>
    simp_all [block,W,D,Prod.swap,dlt,Prod.mk.injEq,eq_comm] <;>ring
lemma δleft (i:Fin n) (f:Fin n→ℝ):(∑j,dlt i j*f j)=f i:=by classical simp [dlt,ite_mul]
lemma δright (i:Fin n) (f:Fin n→ℝ):(∑j,dlt j i*f j)=f i:=by classical simp [dlt,ite_mul]
lemma δsum (i:Fin n):(∑j,dlt i j)=1:=by simp [dlt]
def diff (u:Color n→ℝ) (i:Fin n):ℝ:=∑j,(u (i,j)-u (j,i))
lemma separate_dis (u:Color n→ℝ):
  (∑i:Fin n,∑j:Fin n,∑l:Fin n,∑k:Fin n,dlt i j*(u (i,k)-u (k,i))*(u (j,l)-u (l,j)))=∑i,diff u i^2:=by
  have h(i j l:Fin n):(∑k:Fin n,dlt i j*(u (i,k)-u (k,i))*(u (j,l)-u (l,j)))=dlt i j*diff u i*(u (j,l)-u (l,j)):=by rw [←Finset.sum_mul,←Finset.mul_sum];rfl
  simp_rw [h,←Finset.mul_sum]
  change (∑i,∑j,dlt i j*diff u i*diff u j)=_
  simp_rw [mul_assoc,δleft,sq]
lemma separate_conn (u:Color n→ℝ):
  (∑i:Fin n,∑j:Fin n,∑l:Fin n,∑k:Fin n,2*dlt k l*(u (i,k)*u (k,j)))=2*(∑k:Fin n,(∑i,u (i,k))*(∑j,u (k,j))):=by
  have h(i j l:Fin n):(∑k:Fin n,2*dlt k l*(u (i,k)*u (k,j)))=2*(u (i,l)*u (l,j)):=by simp_rw [mul_assoc,←Finset.mul_sum,δright]
  simp_rw [h,←Finset.mul_sum];congr 1
  have bc(i:Fin n):(∑j:Fin n,∑l:Fin n,u (i,l)*u (l,j))=∑l:Fin n,u (i,l)*(∑j,u (l,j)):=by rw [Finset.sum_comm];simp [Finset.mul_sum]
  simp_rw [bc];rw [Finset.sum_comm];simp [Finset.sum_mul]
lemma separate_diag (u:Color n→ℝ):
  (∑i:Fin n,∑j:Fin n,∑l:Fin n,∑k:Fin n,2*dlt i j*dlt j k*dlt k l*u (i,i)^2)=2*(∑i,u (i,i)^2):=by
  have h(i j l:Fin n):(∑k:Fin n,2*dlt i j*dlt j k*dlt k l*u (i,i)^2)=2*dlt i j*dlt j l*u (i,i)^2:=by
    rw [show (fun k=>2*dlt i j*dlt j k*dlt k l*u (i,i)^2)=(fun k=>dlt k l*(2*dlt i j*dlt j k*u (i,i)^2)) by funext;ring,δright]
  simp_rw [h]
  have g(i j:Fin n):(∑l:Fin n,2*dlt i j*dlt j l*u (i,i)^2)=2*dlt i j*u (i,i)^2:=by simp [←Finset.sum_mul,←Finset.mul_sum,δsum]
  simp_rw [g];have e(i:Fin n):(∑j:Fin n,2*dlt i j*u (i,i)^2)=2*u (i,i)^2:=by simp [←Finset.sum_mul,←Finset.mul_sum,δsum]
  simp_rw [e,Finset.mul_sum]
lemma generic (u:Color n→ℝ):enum u=
    (∑i,diff u i^2)-2*(∑k:Fin n,(∑i,u (i,k))*(∑j,u (k,j)))+2*(∑i,u (i,i)^2):=by
  simp only [enum,resolved,Finset.sum_add_distrib,Finset.sum_sub_distrib,separate_dis,separate_conn,separate_diag]
def scale (z:Cfg n):Cfg n:=fun i=>π*z i
lemma Uform (z:Cfg n) (i j:Fin n):U z (i,j)=1+tij (scale z) i j:=by simp [U,scale,tij,M2RankTwoMoments.H,mul_sub]
lemma rowU (z:Cfg n) (i:Fin n):(∑j,U z (i,j))=(n:ℝ)+row (tij (scale z)) i:=by simp [Uform,row,sum_add_distrib]
lemma colU (z:Cfg n) (i:Fin n):(∑j,U z (j,i))=(n:ℝ)-row (tij (scale z)) i:=by
  simp only [Uform,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,row]
  have h:(∑j,tij (scale z) j i)= -(∑j,tij (scale z) i j):=by rw [←sum_neg_distrib];exact sum_congr rfl fun j _=>Tswap _ _ _
  rw [h];ring
lemma diffU (z:Cfg n) (i:Fin n):diff (U z) i=2*row (tij (scale z)) i:=by rw [diff,sum_sub_distrib,rowU,colU];ring
/-- Literal trace of the square of the adjoint moment map under the conditional ordered
Wick functional. No integration, global Ward relation, or large-rank limit enters. -/
theorem fixed_matrix (z:Cfg n):vacuum (C2 z)= -2*(cubic (scale z)-(n:ℝ)):=by
  rw [entry_census,generic,triple_row]
  let a:=row (tij (scale z))
  have h(i:Fin n):((n:ℝ)-a i)*((n:ℝ)+a i)=(n:ℝ)^2-(a i)^2:=by ring
  have uu (i:Fin n):U z (i,i)=1:=by rw [Uform,Tdiag,add_zero]
  simp only [diffU,mul_pow,colU,rowU,uu,one_pow]
  change (∑i:Fin n,(2:ℝ)^2*(a i)^2)-2*(∑k:Fin n,((n:ℝ)-a k)*((n:ℝ)+a k))+2*(∑_:Fin n,(1:ℝ))=_
  simp [h,←mul_sum,sum_sub_distrib,a];ring
#print axioms entry_census
#print axioms fixed_matrix

end
end AdS4CFT3.M2AllRankColor

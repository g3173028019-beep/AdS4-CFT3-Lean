import AdS4CFT3.OscillatorBracket
/-! Hermitian infinitesimal transformations on the actual oscillator
generators. Normalization is δ_E(x) = i[E,x], so that the compact
Hamiltonian and R operators have their physical real eigenvalues. -/
noncomputable section
namespace AdS4CFT3.OscillatorCommutator
open OscillatorAction GravitinoClifford AdSSymplectic Orthosymplectic
open Matrix
variable {ι T:Type*} [Fintype ι] [DecidableEq ι] [Ring T] [Algebra ℂ T]

def rot : T→ₗ[ℂ]T→ₗ[ℂ]T :=
  LinearMap.mk₂ ℂ (fun e x=>Complex.I • (e*x-x*e))
    (fun e f x=>by rw [add_mul,mul_add];simp only [smul_sub,smul_add];abel)
    (fun c e x=>by rw [smul_mul_assoc,mul_smul_comm,←smul_sub,smul_comm])
    (fun e x y=>by rw [mul_add,add_mul];simp only [smul_sub,smul_add];abel)
    (fun c e x=>by rw [smul_mul_assoc,mul_smul_comm,←smul_sub,smul_comm])

theorem rot_apply (e x:T) : rot e x=Complex.I • (e*x-x*e):=rfl
theorem deriv (e x y:T) : rot e (x*y)=rot e x*y+x*rot e y := by
  have z:e*(x*y)-(x*y)*e=(e*x-x*e)*y+x*(e*y-y*e):=by noncomm_ring
  rw [rot_apply,rot_apply,rot_apply,z,smul_add,smul_mul_assoc,mul_smul_comm]

def col {I:Type*} [Fintype I] (v:I→T) (M:Matrix I I ℝ) (k:I):T:=∑ i,(M i k:ℂ) • v i

theorem weightedC {I J:Type*} [Fintype I] [Fintype J] (v:I→J→T) (M:Matrix I J ℝ) :
    weighted v M=∑ i,∑ j,(M i j:ℂ) • v i j := by simp only [Complex.coe_smul];rfl

private theorem car (D:Data ι T) (a b:ι) : D.g a*D.g b+D.g b*D.g a=if a=b then (2:ℂ) • (1:T) else 0 := by
  by_cases t:a=b
  · subst b;simp [D.sq,two_smul]
  · rw [if_neg t,D.anti a b t,add_neg_cancel]

theorem ferm_ferm (D:Data ι T) (a b c:ι) :
    rot (D.g a*D.g b) (D.g c)=(2*Complex.I) • ((if b=c then D.g a else 0)-(if a=c then D.g b else 0)) := by
  rw [rot_apply]
  have z:(D.g a*D.g b)*D.g c-D.g c*(D.g a*D.g b)=
    D.g a*(D.g b*D.g c+D.g c*D.g b)-(D.g a*D.g c+D.g c*D.g a)*D.g b:=by noncomm_ring
  rw [z,car,car];split_ifs <;> simp [smul_mul_assoc,mul_smul_comm,smul_sub,smul_smul,mul_comm]

@[simp] theorem coe_omega (i j:Fiber) : ((Ω i j:ℝ):ℂ)=(omegaZ i j:ℂ):=by change (((omegaZ i j:ℤ):ℝ):ℂ)=_;simp

theorem bos_bos (D:Data ι T) (i j k:Fiber) :
    rot (D.u i*D.u j) (D.u k)= -(((Ω j k:ℝ):ℂ) • D.u i+((Ω i k:ℝ):ℂ) • D.u j) := by
  rw [rot_apply]
  have z:(D.u i*D.u j)*D.u k-D.u k*(D.u i*D.u j)=
    D.u i*(D.u j*D.u k-D.u k*D.u j)+(D.u i*D.u k-D.u k*D.u i)*D.u j:=by noncomm_ring
  rw [z,D.ccr,D.ccr,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,smul_add,smul_smul,smul_smul,←mul_assoc,←mul_assoc,←pow_two,Complex.I_sq]
  simp [neg_add,add_comm]

theorem bos_ferm (D:Data ι T) (i j:Fiber) (c:ι) : rot (D.u i*D.u j) (D.g c)=0 := by
  have t:Commute (D.u i*D.u j) (D.g c):=(D.cross i c).mul_left (D.cross j c)
  rw [rot_apply,t.eq,sub_self,smul_zero]
theorem ferm_bos (D:Data ι T) (a b:ι) (k:Fiber) : rot (D.g a*D.g b) (D.u k)=0 := by
  have t:Commute (D.g a*D.g b) (D.u k):=(D.cross k a).symm.mul_left (D.cross k b).symm
  rw [rot_apply,t.eq,sub_self,smul_zero]

theorem symmetric_Domega (M:RMat) (hM:IsSymplecticLie M) : (M*Ω).transpose=M*Ω := by
  have h:M.transpose*Ω= -(Ω*M):=eq_neg_of_add_eq_zero_left hM
  have hk:Ω*M.transpose*Ω=M:=by rw [mul_assoc,h,mul_neg,←mul_assoc,omega_square,neg_mul,one_mul,neg_neg]
  rw [Matrix.transpose_mul,omega_skew,Matrix.neg_mul]
  calc
    _=(Ω*M.transpose)*(Ω*Ω):=by rw [omega_square,mul_neg,mul_one]
    _=M*Ω:=by rw [←mul_assoc,hk]

theorem transform_sum {I J:Type*} [Fintype I] [Fintype J] (v w:I→J→T) (M:Matrix I J ℝ)
    (c d:ℂ) (x:T) (localAction:∀ i j,rot (v i j) x=c • w i j) :
    rot (d • weighted v M) x=(d*c) • weighted w M := by
  change rot.flip x (d • weighted v M)=_
  rw [map_smul,weightedC,weightedC,map_sum]
  simp only [map_sum,map_smul,LinearMap.flip_apply,localAction,mul_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;rw [smul_comm (M i j:ℂ) c]

theorem unchanged {I J:Type*} [Fintype I] [Fintype J] (v:I→J→T) (M:Matrix I J ℝ)
    (c:ℂ) (x:T) (k:∀ i j,rot (v i j) x=0) : rot (c • weighted v M) x=0 := by
  rw [transform_sum v (fun _ _=>0) M 0 c x (fun i j=>by simp [k i j]),mul_zero,zero_smul]

theorem ferm_cols (v:ι→T) (M:Matrix ι ι ℝ) (c:ι) (hs:M.transpose= -M) :
    weighted (fun a b=>(if b=c then v a else 0)-(if a=c then v b else 0)) M=(2:ℂ) • col v M c := by
  have sk (i:ι) : M c i= -(M i c):=congrFun (congrFun hs i) c
  rw [weightedC]
  simp only [smul_sub,Finset.sum_sub_distrib,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.sum_ite_eq,
    Finset.mem_univ,if_true]
  rw [Finset.sum_comm (f:=fun a b=>if a=c then (M a b:ℂ) • v b else 0)]
  simp [col,Finset.sum_ite_eq',sk,Finset.sum_neg_distrib,two_smul]

theorem bos_cols (v:Fiber→T) (M C:RMat) (k:Fiber) (hs:M.transpose=M) :
    weighted (fun i j=>(C j k:ℂ) • v i+(C i k:ℂ) • v j) M=(2:ℂ) • col v (M*C) k := by
  have sy (i j:Fiber) : M j i=M i j:=congrFun (congrFun hs i) j
  rw [weightedC]
  simp only [smul_add,Finset.sum_add_distrib,smul_smul]
  have comp : (∑ i,∑ j,((M i j:ℂ)*(C j k:ℂ)) • v i)=col v (M*C) k:=by
    simp [col,Matrix.mul_apply,Complex.ofReal_sum,Finset.sum_smul]
  rw [Finset.sum_comm (f:=fun i j=>((M i j:ℂ)*(C i k:ℂ)) • v j)]
  have flip : (∑ j,∑ i,((M i j:ℂ)*(C i k:ℂ)) • v j)=(∑ j,∑ i,((M j i:ℂ)*(C i k:ℂ)) • v j):=by
    apply Finset.sum_congr rfl;intro j _;apply Finset.sum_congr rfl;intro i _;rw [sy j i]
  rw [flip,comp,two_smul]

/-- Differentiate the *actual* even operator on the two fundamental
oscillators. These are column actions: the skew internal matrix then
appears with minus right multiplication on an odd coefficient matrix. -/
theorem fundamentals (D:Data ι T) (A:Internal ι) (M:RMat)
    (hA:A.transpose= -A) (hM:IsSymplecticLie M) :
    (∀ k,rot (even D (A,M)) (D.u k)=col D.u M k) ∧
    (∀ c,rot (even D (A,M)) (D.g c)=col D.g A c) := by
  have sep (x:T) : rot (even D (A,M)) x=
      rot ((-Complex.I/4) • weighted (fun a b=>D.g a*D.g b) A) x+
      rot ((1/2:ℂ) • weighted (fun i j=>D.u i*D.u j) (M*Ω)) x := by
    change rot.flip x (_+_)=_;rw [map_add];rfl
  constructor
  · intro k;rw [sep,unchanged _ _ _ _ (fun a b=>ferm_bos D a b k),zero_add]
    rw [transform_sum _ _ _ (-1) _ _ (fun i j=>by rw [bos_bos,neg_one_smul]),bos_cols _ _ _ _ (symmetric_Domega M hM),
      Matrix.mul_assoc,omega_square,Matrix.mul_neg,Matrix.mul_one,smul_smul]
    norm_num [col,Finset.sum_neg_distrib]
  · intro c;rw [sep,unchanged _ _ _ _ (fun i j=>bos_ferm D i j c),add_zero]
    rw [transform_sum _ _ _ _ _ _ (fun a b=>ferm_ferm D a b c),ferm_cols _ _ _ hA,smul_smul]
    have ec:(-Complex.I/4)*(2*Complex.I)*2=1:=by ring_nf;simp [Complex.I_sq]
    rw [ec,one_smul]

end AdS4CFT3.OscillatorCommutator
#print axioms AdS4CFT3.OscillatorCommutator.fundamentals

import AdS4CFT3.SingletonUnitaryOsp
/-! Propagation of every homogeneous osp Lie bracket and both adjoint
conditions through the actual graded tensor coproduct. -/
noncomputable section
namespace AdS4CFT3.GradedOspRepresentation
open Orthosymplectic GravitinoClifford AdSSymplectic OscillatorCommutator OscillatorBracket
open SingletonKets SingletonUnitaryOsp GradedKetModel KetTensor Module
set_option backward.isDefEq.respectTransparency false
variable {ι I J:Type*} [Fintype ι] [DecidableEq ι] [DecidableEq I] [DecidableEq J]

structure Full (A:Model ι I) : Prop where
  parity_even : ∀ X,Commute A.parity (A.even X)
  symmetric : ∀ a m,a.transpose= -a → IsSymplecticLie m → Adj (A.even (a,m)) (A.even (a,m))
  mixed : ∀ a m Q,a.transpose= -a → IsSymplecticLie m → rot (A.even (a,m)) (A.odd Q)=A.odd (m*Q-Q*a)
  body : ∀ a b m n,a.transpose= -a → IsSymplecticLie m → rot (A.even (a,m)) (A.even (b,n))=A.even (a*b-b*a,m*n-n*m)

private theorem polar {T:Type*} [Ring T] [Algebra ℂ T] (a b z:T)
    (eq:(a*a+a*a)+z+(z+(b*b+b*b))=(a+b)*(a+b)+(a+b)*(a+b)) : z=a*b+b*a := by
  have h:(2:ℂ) • z=(2:ℂ) • (a*b+b*a):=by simp only [two_smul];linear_combination (norm := noncomm_ring) eq
  exact smul_right_injective T (by norm_num : (2:ℂ)≠0) h

/-- The checked square law on a real-linear common core determines the
arbitrary pair law by polarization, including for every tensor power. -/
theorem odd_pair (A:Model ι I) (Q P:Odd ι) :
    A.even (ri Q P,ad Q P)=A.odd Q*A.odd P+A.odd P*A.odd Q := by
  have rhs (U V W:Odd ι):blocks U (V+W)=blocks U V+blocks U W:=by
    rw [blocks_sym,blocks_add,blocks_sym V U,blocks_sym W U]
  have hp:blocks (Q+P) (Q+P)=blocks Q Q+blocks Q P+(blocks Q P+blocks P P):=by
    rw [blocks_add,rhs,rhs,blocks_sym P Q]
  have e:=A.square (Q+P);change A.even (blocks (Q+P) (Q+P))=_ at e
  have sq (Z:Odd ι):A.even (blocks Z Z)=(2:ℝ) • (A.odd Z*A.odd Z):=A.square Z
  simp only [hp,map_add,sq,two_smul] at e
  exact polar (A.odd Q) (A.odd P) _ e

private theorem negOp {K:Type*} (U:Op K) : -U=(-1:ℂ) • U := by
  apply LinearMap.ext;intro x;apply Finsupp.ext;intro i;change -(U x i)=(-1:ℂ)*(U x i);ring
private theorem splitOp {K:Type*} (u v:Op K) : u-v=u+(-v):=by
  apply LinearMap.ext;intro x;apply Finsupp.ext;intro i;change u x i-v x i=u x i+ -(v x i);ring
private theorem subL (u v:Op I) (w:Op J) : both (u-v) w=both u w-both v w := by
  rw [splitOp,splitOp,negOp v,add_l,smul_l,←negOp]
private theorem subR (u:Op I) (v w:Op J) : both u (v-w)=both u v-both u w := by
  rw [splitOp,splitOp,negOp w,add_r,smul_r,←negOp]
private theorem zeroL (w:Op J) : both (0:Op I) w=0 := by apply ext_pure;intro x y;simp
private theorem zeroR (u:Op I) : both u (0:Op J)=0 := by apply ext_pure;intro x y;simp
private theorem left_rot (u x:Op I) (y:Op J) : rot (both u (1:Op J)) (both x y)=both (rot u x) y := by
  rw [rot_apply,rot_apply,both_mul,both_mul,one_mul,mul_one,←subL,←smul_l]
private theorem right_rot (u:Op J) (x:Op I) (y:Op J) : rot (both (1:Op I) u) (both x y)=both x (rot u y) := by
  rw [rot_apply,rot_apply,both_mul,both_mul,one_mul,mul_one,←subR,←smul_r]
private theorem rot_add_l {T:Type*} [Ring T] [Algebra ℂ T] (a b c:T) : rot (a+b) c=rot a c+rot b c:=by change rot.flip c (a+b)=_;rw [map_add];rfl
private theorem rot_id {T:Type*} [Ring T] [Algebra ℂ T] (x:T) : rot x 1=0:=by simp [rot_apply]
private theorem rot_comm {T:Type*} [Ring T] [Algebra ℂ T] (x y:T) (h:Commute y x) : rot x y=0:=by rw [rot_apply,h.symm.eq,sub_self,smul_zero]

variable {A:Model ι I} {B:Model ι J}

private theorem product_p (hA:Full A) (hB:Full B) (X:Internal ι×RMat) :
    Commute (product A B).parity ((product A B).even X) := by
  change Commute (both A.parity B.parity) (both (A.even X) (1:Op J)+both (1:Op I) (B.even X))
  apply Commute.add_right
  · change both A.parity B.parity*both (A.even X) (1:Op J)=both (A.even X) 1*both A.parity B.parity;rw [both_mul,both_mul,one_mul,mul_one,(hA.parity_even X).eq]
  · change both A.parity B.parity*both (1:Op I) (B.even X)=both 1 (B.even X)*both A.parity B.parity;rw [both_mul,both_mul,one_mul,mul_one,(hB.parity_even X).eq]

private theorem product_s (hA:Full A) (hB:Full B) (a:Internal ι) (m:RMat) (ha:a.transpose= -a) (hm:IsSymplecticLie m) :
    Adj ((product A B).even (a,m)) ((product A B).even (a,m)) := by
  change Adj (both (A.even (a,m)) (1:Op J)+both (1:Op I) (B.even (a,m))) (both (A.even (a,m)) (1:Op J)+both (1:Op I) (B.even (a,m)))
  apply adjA
  · exact adj (hA.symmetric a m ha hm) (show Adj (1:Op J) 1 from fun _ _=>rfl)
  · exact adj (show Adj (1:Op I) 1 from fun _ _=>rfl) (hB.symmetric a m ha hm)

private theorem product_m (hA:Full A) (hB:Full B) (a:Internal ι) (m:RMat) (Q:Odd ι) (ha:a.transpose= -a) (hm:IsSymplecticLie m) :
    rot ((product A B).even (a,m)) ((product A B).odd Q)=(product A B).odd (m*Q-Q*a) := by
  simp only [GradedKetModel.product,GradedKetModel.even,GradedKetModel.odd,LinearMap.coe_mk,AddHom.coe_mk]
  rw [rot_add_l,map_add,map_add,left_rot,left_rot,right_rot,right_rot]
  rw [rot_comm (A.even (a,m)) A.parity (hA.parity_even _),rot_id,zeroL,zeroR,add_zero,zero_add,hA.mixed _ _ _ ha hm,hB.mixed _ _ _ ha hm]

private theorem product_b (hA:Full A) (hB:Full B) (a b:Internal ι) (m n:RMat) (ha:a.transpose= -a) (hm:IsSymplecticLie m) :
    rot ((product A B).even (a,m)) ((product A B).even (b,n))=(product A B).even (a*b-b*a,m*n-n*m) := by
  simp only [GradedKetModel.product,GradedKetModel.even,LinearMap.coe_mk,AddHom.coe_mk]
  rw [rot_add_l,map_add,map_add,left_rot,left_rot,right_rot,right_rot]
  rw [rot_id,rot_id,zeroL,zeroR,add_zero,zero_add,hA.body _ _ _ _ ha hm,hB.body _ _ _ _ ha hm]


theorem product_full (hA:Full A) (hB:Full B) : GradedOspRepresentation.Full (GradedKetModel.product A B) :=
  ⟨product_p hA hB,product_s hA hB,product_m hA hB,product_b hA hB⟩

end AdS4CFT3.GradedOspRepresentation
#print axioms AdS4CFT3.GradedOspRepresentation.product_full
#print axioms AdS4CFT3.GradedOspRepresentation.odd_pair

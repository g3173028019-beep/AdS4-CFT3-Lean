import AdS4CFT3.D4FluxAmbientDualRadialOscillator

/-! # Orthogonal rotation covariance of the actual polynomial form calculus

The infinitesimal pullback rotates both Cartesian coordinates
and their exterior covectors. The total plane generator is the
coordinate orbital generator plus the exterior generator
w_i c_j−w_j c_i. Its commutators with the four primitive Weyl/CAR
vectors obey the same rotation law. Consequently all contracted
operators (d, δ, radial wedge/insertion, Laplacian, Euler, grade)
commute with the total generator. The simultaneous four-plane
Hopf generator is their sum and preserves every actual
differential kernel and Cartan/Fischer lifting. -/
noncomputable section
namespace AdS4CFT3.D4FluxAmbientFormRotationCovariance
open D4FluxAmbientFormOscillator D4FluxAmbientDualRadialOscillator
variable {V:Type*} [AddCommGroup V] [Module ℂ V] (A:Ops V)

def coordinateRot (i j:Axis):End V:=(A.x i).comp (A.p j)-(A.x j).comp (A.p i)
def exteriorRot (i j:Axis):End V:=(A.w i).comp (A.c j)-(A.w j).comp (A.c i)
def totalRot (i j:Axis):End V:=coordinateRot A i j+exteriorRot A i j
theorem coord_apply (i j:Axis) (T:V):coordinateRot A i j T=A.x i (A.p j T)-A.x j (A.p i T):=rfl
theorem ext_apply (i j:Axis) (T:V):exteriorRot A i j T=A.w i (A.c j T)-A.w j (A.c i T):=rfl

def vectorLaw (f:Axis→End V) (i j a:Axis) (T:V):V:=
  (if a=j then f i T else 0)-(if a=i then f j T else 0)

theorem coord_p (i j a:Axis) (T:V):
    coordinateRot A i j (A.p a T)=A.p a (coordinateRot A i j T)+vectorLaw A.p i j a T:=by
  simp only [coord_apply,vectorLaw,map_sub,A.px,map_add,A.pp a j,A.pp a i]
  abel
theorem coord_x (i j a:Axis) (T:V):
    coordinateRot A i j (A.x a T)=A.x a (coordinateRot A i j T)+vectorLaw A.x i j a T:=by
  simp only [coord_apply,vectorLaw,A.px,map_add,map_sub,A.xx i a,A.xx j a,eq_comm]
  split_ifs <;> (try simp) <;> abel
theorem coord_w (i j a:Axis) (T:V):
    coordinateRot A i j (A.w a T)=A.w a (coordinateRot A i j T):=by
  simp only [coord_apply,map_sub,A.pw,A.xw]
theorem coord_c (i j a:Axis) (T:V):
    coordinateRot A i j (A.c a T)=A.c a (coordinateRot A i j T):=by
  simp only [coord_apply,map_sub,A.pc,A.xc]
theorem ext_p (i j a:Axis) (T:V):
    exteriorRot A i j (A.p a T)=A.p a (exteriorRot A i j T):=by
  simp only [ext_apply,map_sub,←A.pc,←A.pw]
theorem ext_x (i j a:Axis) (T:V):
    exteriorRot A i j (A.x a T)=A.x a (exteriorRot A i j T):=by
  simp only [ext_apply,map_sub,←A.xc,←A.xw]
theorem ext_w (i j a:Axis) (T:V):
    exteriorRot A i j (A.w a T)=A.w a (exteriorRot A i j T)+vectorLaw A.w i j a T:=by
  have C (k:Axis) (T:V):A.c k (A.w a T)=(if k=a then T else 0)-A.w a (A.c k T):=
    eq_sub_of_add_eq (A.cw k a T)
  have W (k:Axis) (T:V):A.w k (A.w a T)= -A.w a (A.w k T):=
    eq_neg_iff_add_eq_zero.mpr (A.ww k a T)
  simp only [ext_apply,vectorLaw,C,map_sub,W,sub_neg_eq_add,eq_comm]
  split_ifs <;> (try simp) <;> abel
theorem ext_c (i j a:Axis) (T:V):
    exteriorRot A i j (A.c a T)=A.c a (exteriorRot A i j T)+vectorLaw A.c i j a T:=by
  have C (k:Axis) (T:V):A.c k (A.c a T)= -A.c a (A.c k T):=
    eq_neg_iff_add_eq_zero.mpr (A.cc k a T)
  have W (k:Axis) (T:V):A.c a (A.w k T)=(if a=k then T else 0)-A.w k (A.c a T):=
    eq_sub_of_add_eq (A.cw a k T)
  simp only [ext_apply,vectorLaw,C,map_neg,map_sub,W]
  abel
theorem rot_p (i j a:Axis) (T:V):
    totalRot A i j (A.p a T)=A.p a (totalRot A i j T)+vectorLaw A.p i j a T:=by
  simp only [totalRot,LinearMap.add_apply,coord_p,ext_p,map_add];abel
theorem rot_x (i j a:Axis) (T:V):
    totalRot A i j (A.x a T)=A.x a (totalRot A i j T)+vectorLaw A.x i j a T:=by
  simp only [totalRot,LinearMap.add_apply,coord_x,ext_x,map_add];abel
theorem rot_w (i j a:Axis) (T:V):
    totalRot A i j (A.w a T)=A.w a (totalRot A i j T)+vectorLaw A.w i j a T:=by
  simp only [totalRot,LinearMap.add_apply,coord_w,ext_w,map_add];abel
theorem rot_c (i j a:Axis) (T:V):
    totalRot A i j (A.c a T)=A.c a (totalRot A i j T)+vectorLaw A.c i j a T:=by
  simp only [totalRot,LinearMap.add_apply,coord_c,ext_c,map_add];abel

/-- Two rotating vectors have an invariant contracted product. -/
theorem contracted_commute (i j:Axis) (f g:Axis→End V)
    (hf:∀a T,totalRot A i j (f a T)=f a (totalRot A i j T)+vectorLaw f i j a T)
    (hg:∀a T,totalRot A i j (g a T)=g a (totalRot A i j T)+vectorLaw g i j a T)
    (T:V):totalRot A i j (compose f g T)=compose f g (totalRot A i j T):=by
  simp only [compose_apply,map_sum,hf,hg,map_add,vectorLaw,map_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have E (k:Axis) (U:V):(∑a:Axis,f a (if a=k then U else 0))=f k U:=by
    rw [Finset.sum_eq_single k]
    · simp
    · intro a _ ha;simp [ha]
    · simp
  have F (k:Axis) (v:Axis→V):(∑a:Axis,if a=k then v a else 0)=v k:=by
    rw [Finset.sum_eq_single k]
    · simp
    · intro a _ ha;simp [ha]
    · simp
  rw [E,E,F,F]
  abel
theorem rot_derivative (i j:Axis) (T:V):totalRot A i j (exterior A T)=exterior A (totalRot A i j T):=
  contracted_commute A i j A.w A.p (rot_w A i j) (rot_p A i j) T
theorem rot_codiff (i j:Axis) (T:V):totalRot A i j (codiff A T)=codiff A (totalRot A i j T):=
  contracted_commute A i j A.c A.p (rot_c A i j) (rot_p A i j) T
theorem rot_radial (i j:Axis) (T:V):totalRot A i j (radial A T)=radial A (totalRot A i j T):=
  contracted_commute A i j A.c A.x (rot_c A i j) (rot_x A i j) T
theorem rot_wedge (i j:Axis) (T:V):totalRot A i j (wedgeRadial A T)=wedgeRadial A (totalRot A i j T):=
  contracted_commute A i j A.w A.x (rot_w A i j) (rot_x A i j) T
theorem rot_lap (i j:Axis) (T:V):totalRot A i j (lap A T)=lap A (totalRot A i j T):=
  contracted_commute A i j A.p A.p (rot_p A i j) (rot_p A i j) T
theorem rot_euler (i j:Axis) (T:V):totalRot A i j (euler A T)=euler A (totalRot A i j T):=
  contracted_commute A i j A.x A.p (rot_x A i j) (rot_p A i j) T
theorem rot_degree (i j:Axis) (T:V):totalRot A i j (degree A T)=degree A (totalRot A i j T):=
  contracted_commute A i j A.w A.c (rot_w A i j) (rot_c A i j) T
theorem rot_radiusSquare (i j:Axis) (T:V):totalRot A i j (radiusSquare A T)=radiusSquare A (totalRot A i j T):=
  contracted_commute A i j A.x A.x (rot_x A i j) (rot_x A i j) T
end D4FluxAmbientFormRotationCovariance
#print axioms AdS4CFT3.D4FluxAmbientFormRotationCovariance.rot_derivative
#print axioms AdS4CFT3.D4FluxAmbientFormRotationCovariance.rot_codiff
#print axioms AdS4CFT3.D4FluxAmbientFormRotationCovariance.rot_lap

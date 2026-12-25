import AdS4CFT3.D4FluxAmbientFormOscillator

/-! # Coefficient Euler degree and exterior form degree of ambient waves

The number operator N=Σ wedge_i contraction_i measures the exterior
degree. Its creation/contraction commutators follow directly from the
CAR, while coordinate Euler commutators follow from the Weyl rule.
Together these prove that d and radial contraction raise/lower the
correct two independent grades; the coefficient degree is not
confused with form Lie weight. -/
noncomputable section
namespace AdS4CFT3.D4FluxAmbientFormGradeShift
open D4FluxAmbientFormOscillator
variable {V:Type*} [AddCommGroup V] [Module ℂ V] (A:Ops V)
theorem degree_w (j:Axis) (f:V):degree A (A.w j f)=A.w j (degree A f)+A.w j f:=by
  have CW (i:Axis):A.c i (A.w j f)=(if i=j then f else 0)-A.w j (A.c i f):=
    eq_sub_of_add_eq (A.cw i j f)
  have WW (i:Axis) (g:V):A.w i (A.w j g)= -A.w j (A.w i g):=
    eq_neg_iff_add_eq_zero.mpr (A.ww i j g)
  simp only [degree,compose_apply,CW,map_sub,WW,sub_neg_eq_add,Finset.sum_add_distrib,←map_sum]
  have E:(∑i:Axis,A.w i (if i=j then f else 0))=A.w j f:=by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi;simp [hi]
    · simp
  rw [E,add_comm]
theorem degree_c (j:Axis) (f:V):degree A (A.c j f)=A.c j (degree A f)-A.c j f:=by
  have CC (i:Axis) (g:V):A.c i (A.c j g)= -A.c j (A.c i g):=
    eq_neg_iff_add_eq_zero.mpr (A.cc i j g)
  have WC (i:Axis) (g:V):A.w i (A.c j g)=(if j=i then g else 0)-A.c j (A.w i g):=by
    exact eq_sub_of_add_eq (by rw [add_comm];exact A.cw j i g)
  simp only [degree,compose_apply,CC,map_neg,WC,neg_sub,Finset.sum_sub_distrib,←map_sum]
  have H:(∑i:Axis,if j=i then A.c i f else 0)=A.c j f:=by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi;simp [Ne.symm hi]
    · simp
  rw [H]
theorem degree_x (j:Axis) (f:V):degree A (A.x j f)=A.x j (degree A f):=by
  simp only [degree,compose_apply,←A.xc,←A.xw,map_sum]
theorem degree_p (j:Axis) (f:V):degree A (A.p j f)=A.p j (degree A f):=by
  simp only [degree,compose_apply,←A.pc,←A.pw,map_sum]
theorem euler_x (j:Axis) (f:V):euler A (A.x j f)=A.x j (euler A f)+A.x j f:=by
  simp only [euler,compose_apply,A.px,map_add,A.xx _ j,Finset.sum_add_distrib,←map_sum]
  have H:(∑i:Axis,A.x i (if i=j then f else 0))=A.x j f:=by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi;simp [hi]
    · simp
  rw [H,add_comm]
theorem euler_p (j:Axis) (f:V):euler A (A.p j f)=A.p j (euler A f)-A.p j f:=by
  have E:A.p j (euler A f)=A.p j f+euler A (A.p j f):=by
    simp only [euler,compose_apply,map_sum,A.px,A.pp j,Finset.sum_add_distrib]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi;simp [Ne.symm hi]
    · simp
  rw [E];abel
theorem euler_w (j:Axis) (f:V):euler A (A.w j f)=A.w j (euler A f):=by
  simp only [euler,compose_apply,A.pw,A.xw,map_sum]
theorem euler_c (j:Axis) (f:V):euler A (A.c j f)=A.c j (euler A f):=by
  simp only [euler,compose_apply,A.pc,A.xc,map_sum]

theorem degree_exterior (f:V):degree A (exterior A f)=exterior A (degree A f)+exterior A f:=by
  simp only [exterior,compose_apply,map_sum,degree_w,degree_p,Finset.sum_add_distrib]
theorem degree_radial (f:V):degree A (radial A f)=radial A (degree A f)-radial A f:=by
  simp only [radial,compose_apply,map_sum,degree_c,degree_x,Finset.sum_sub_distrib]
theorem euler_exterior (f:V):euler A (exterior A f)=exterior A (euler A f)-exterior A f:=by
  simp only [exterior,compose_apply,map_sum,euler_w,euler_p,map_sub,Finset.sum_sub_distrib]
theorem euler_radial (f:V):euler A (radial A f)=radial A (euler A f)+radial A f:=by
  simp only [radial,compose_apply,map_sum,euler_c,euler_x,map_add,Finset.sum_add_distrib]
end D4FluxAmbientFormGradeShift
#print axioms AdS4CFT3.D4FluxAmbientFormGradeShift.degree_exterior
#print axioms AdS4CFT3.D4FluxAmbientFormGradeShift.euler_radial

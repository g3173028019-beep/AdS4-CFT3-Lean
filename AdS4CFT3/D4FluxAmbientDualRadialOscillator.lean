import AdS4CFT3.D4FluxAmbientFormGradeShift

/-! # Dual Cartan homotopy and scalar radial oscillator

Exchanging actual creation with contraction gives another CAR/Weyl
realization. Its Cartan weight is Euler + 8 − form degree; hence
δ(x∧)+ (x∧)δ has that weight, while d anticommutes with x∧.
The scalar radius-squared operator obeys [d,r²]=2x∧,
[δ,r²]=2ι_x and [Δ,r²]=4 Euler+16. These are the needed
operators for the genuine harmonic-polynomial form decomposition,
not counting formulas inferred from representation labels. -/
noncomputable section
namespace AdS4CFT3.D4FluxAmbientDualRadialOscillator
open D4FluxAmbientFormOscillator D4FluxAmbientFormGradeShift
variable {V:Type*} [AddCommGroup V] [Module ℂ V] (A:Ops V)

def dual:Ops V where
  x:=A.x
  p:=A.p
  w:=A.c
  c:=A.w
  px:=A.px
  pp:=A.pp
  xx:=A.xx
  pw:=A.pc
  pc:=A.pw
  xw:=A.xc
  xc:=A.xw
  ww:=A.cc
  cc:=A.ww
  cw i j f:=by rw [add_comm,A.cw];simp [eq_comm]
theorem dual_degree (f:V):degree (dual A) f=(8:ℂ) • f-degree A f:=by
  have E:degree (dual A) f+degree A f=(8:ℂ) • f:=by
    simp only [degree,compose_apply,dual,←Finset.sum_add_distrib,A.cw,if_pos rfl]
    norm_num [Finset.sum_const,Fintype.card_fin]
    exact (Nat.cast_smul_eq_nsmul (R:=ℂ) 8 f).symm
  exact eq_sub_of_add_eq E
theorem dual_cartan (f:V):codiff A (wedgeRadial A f)+wedgeRadial A (codiff A f)=
    euler A f+(8:ℂ) • f-degree A f:=by
  have E:=cartan (dual A) f
  change codiff A (wedgeRadial A f)+wedgeRadial A (codiff A f)=euler A f+degree (dual A) f at E
  rw [dual_degree] at E
  rw [E]
  abel
theorem d_wedge_radial (f:V):exterior A (wedgeRadial A f)+wedgeRadial A (exterior A f)=0:=
  c_radial (dual A) f
theorem lap_wedge_radial (f:V):lap A (wedgeRadial A f)=wedgeRadial A (lap A f)+(2:ℂ) • exterior A f:=
  lap_radial (dual A) f
theorem lap_codiff (f:V):lap A (codiff A f)=codiff A (lap A f):=lap_exterior (dual A) f

theorem degree_codiff (f:V):degree A (codiff A f)=codiff A (degree A f)-codiff A f:=by
  simp only [codiff,compose_apply,map_sum,degree_c,degree_p,Finset.sum_sub_distrib]
theorem euler_codiff (f:V):euler A (codiff A f)=codiff A (euler A f)-codiff A f:=
  euler_exterior (dual A) f
theorem degree_wedge_radial (f:V):degree A (wedgeRadial A f)=wedgeRadial A (degree A f)+wedgeRadial A f:=by
  simp only [wedgeRadial,compose_apply,map_sum,degree_w,degree_x,Finset.sum_add_distrib]
theorem euler_wedge_radial (f:V):euler A (wedgeRadial A f)=wedgeRadial A (euler A f)+wedgeRadial A f:=
  euler_radial (dual A) f

def radiusSquare:End V:=compose A.x A.x
theorem derivative_radiusSquare (i:Axis) (f:V):
    A.p i (radiusSquare A f)=radiusSquare A (A.p i f)+(2:ℂ) • A.x i f:=by
  simp only [radiusSquare,compose_apply,map_sum,A.px,map_add,Finset.sum_add_distrib]
  have Z:(∑j:Axis,if i=j then A.x j f else 0)=A.x i f:=by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj;simp [Ne.symm hj]
    · simp
  have J:(∑j:Axis,A.x j (if i=j then f else 0))=A.x i f:=by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj;simp [Ne.symm hj]
    · simp
  rw [Z,J,two_smul]
  abel
theorem radius_comm_w (i:Axis) (f:V):
    radiusSquare A (A.w i f)=A.w i (radiusSquare A f):=by
  simp only [radiusSquare,compose_apply,map_sum,A.xw]
theorem radius_comm_c (i:Axis) (f:V):
    radiusSquare A (A.c i f)=A.c i (radiusSquare A f):=by
  simp only [radiusSquare,compose_apply,map_sum,A.xc]
theorem radius_comm_x (i:Axis) (f:V):
    radiusSquare A (A.x i f)=A.x i (radiusSquare A f):=by
  simp only [radiusSquare,compose_apply,map_sum,A.xx _ i]
theorem d_radiusSquare (f:V):
    exterior A (radiusSquare A f)=radiusSquare A (exterior A f)+(2:ℂ) • wedgeRadial A f:=by
  simp only [exterior,wedgeRadial,compose_apply,derivative_radiusSquare,map_add,map_smul,←radius_comm_w,
    Finset.sum_add_distrib,←map_sum,Finset.smul_sum]
theorem c_radiusSquare (f:V):
    codiff A (radiusSquare A f)=radiusSquare A (codiff A f)+(2:ℂ) • radial A f:=
  d_radiusSquare (dual A) f
theorem derivative2_radiusSquare (i:Axis) (f:V):
    A.p i (A.p i (radiusSquare A f))=radiusSquare A (A.p i (A.p i f))+
      (4:ℂ) • A.x i (A.p i f)+(2:ℂ) • f:=by
  rw [derivative_radiusSquare,map_add,derivative_radiusSquare,map_smul,A.px,if_pos rfl,smul_add]
  rw [show (4:ℂ)=(2:ℂ)+2 by norm_num,add_smul]
  abel
theorem lap_radiusSquare (f:V):
    lap A (radiusSquare A f)=radiusSquare A (lap A f)+(4:ℂ) • euler A f+(16:ℂ) • f:=by
  simp only [lap,euler,compose_apply,derivative2_radiusSquare,Finset.sum_add_distrib,←Finset.smul_sum,←map_sum]
  norm_num [Finset.sum_const,Fintype.card_fin,smul_smul]
  rw [←Nat.cast_smul_eq_nsmul (R:=ℂ) 8 f,smul_smul]
  norm_num
theorem euler_radiusSquare (f:V):euler A (radiusSquare A f)=radiusSquare A (euler A f)+(2:ℂ) • radiusSquare A f:=by
  simp only [radiusSquare,compose_apply,map_sum,euler_x,map_add,Finset.sum_add_distrib]
  rw [two_smul]
  abel
theorem degree_radiusSquare (f:V):degree A (radiusSquare A f)=radiusSquare A (degree A f):=by
  simp only [radiusSquare,compose_apply,map_sum,degree_x]
end D4FluxAmbientDualRadialOscillator
#print axioms AdS4CFT3.D4FluxAmbientDualRadialOscillator.dual_cartan
#print axioms AdS4CFT3.D4FluxAmbientDualRadialOscillator.lap_radiusSquare
#print axioms AdS4CFT3.D4FluxAmbientDualRadialOscillator.d_radiusSquare

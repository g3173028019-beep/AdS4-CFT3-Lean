import Mathlib

/-! # Ambient polynomial differential forms: exterior/Weyl calculus

The commuting coordinate and derivative operators act on polynomial
coefficients, while creation and contraction act on the exterior
factor. Their canonical identities derive the de Rham differential,
positive Laplacian, radial contraction, and the Cartan formula.
This operator layer is a coordinate-free algebraic implementation
of the actual ambient polynomial form complex; its concrete
Clifford exterior realization is supplied separately. -/
noncomputable section
namespace AdS4CFT3.D4FluxAmbientFormOscillator
abbrev Axis:=Fin 8
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
abbrev End (V:Type*) [AddCommGroup V] [Module ℂ V]:=V→ₗ[ℂ] V
structure Ops (V:Type*) [AddCommGroup V] [Module ℂ V] where
  x:Axis→End V
  p:Axis→End V
  w:Axis→End V
  c:Axis→End V
  px:∀i j f,p i (x j f)=(if i=j then f else 0)+x j (p i f)
  pp:∀i j f,p i (p j f)=p j (p i f)
  xx:∀i j f,x i (x j f)=x j (x i f)
  pw:∀i j f,p i (w j f)=w j (p i f)
  pc:∀i j f,p i (c j f)=c j (p i f)
  xw:∀i j f,x i (w j f)=w j (x i f)
  xc:∀i j f,x i (c j f)=c j (x i f)
  ww:∀i j f,w i (w j f)+w j (w i f)=0
  cc:∀i j f,c i (c j f)+c j (c i f)=0
  cw:∀i j f,c i (w j f)+w j (c i f)=if i=j then f else 0

def compose (a b:Axis→End V):End V:=∑i,(a i).comp (b i)
theorem compose_apply (a b:Axis→End V) (f:V):compose a b f=∑i,a i (b i f):=by simp [compose,LinearMap.sum_apply]
def exterior (A:Ops V):End V:=compose A.w A.p
def codiff (A:Ops V):End V:=compose A.c A.p
def radial (A:Ops V):End V:=compose A.c A.x
def wedgeRadial (A:Ops V):End V:=compose A.w A.x
def lap (A:Ops V):End V:=compose A.p A.p
def euler (A:Ops V):End V:=compose A.x A.p
def degree (A:Ops V):End V:=compose A.w A.c

theorem twice_zero (v:V) (h:v+v=0):v=0:=by
  have E:(2:ℂ) • v=0:=by rw [two_smul,h]
  exact (smul_eq_zero.mp E).resolve_left (by norm_num)
theorem contraction_square (A:Ops V) (i:Axis) (f:V):A.c i (A.c i f)=0:=twice_zero _ (A.cc i i f)
theorem exterior_square (A:Ops V) (i:Axis) (f:V):A.w i (A.w i f)=0:=twice_zero _ (A.ww i i f)

theorem square_zero (a b:Axis→End V)
    (ha:∀i j f,a i (a j f)+a j (a i f)=0)
    (hb:∀i j f,b i (b j f)=b j (b i f))
    (hc:∀i j f,b i (a j f)=a j (b i f))
    (f:V):compose a b (compose a b f)=0:=by
  have E:compose a b (compose a b f)=∑i:Axis,∑j:Axis,a i (a j (b i (b j f))):=by
    simp only [compose_apply,map_sum,hc]
    exact Finset.sum_comm
  have H:compose a b (compose a b f)=∑i:Axis,∑j:Axis,a j (a i (b i (b j f))):=by
    rw [E,Finset.sum_comm]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    rw [hb]
  apply twice_zero
  conv_lhs=>lhs;rw [E]
  conv_lhs=>rhs;rw [H]
  simp only [←Finset.sum_add_distrib,ha,Finset.sum_const_zero]
theorem d_squared (A:Ops V) (f:V):exterior A (exterior A f)=0:=square_zero A.w A.p A.ww A.pp A.pw f
theorem c_squared (A:Ops V) (f:V):codiff A (codiff A f)=0:=square_zero A.c A.p A.cc A.pp A.pc f
theorem r_squared (A:Ops V) (f:V):radial A (radial A f)=0:=square_zero A.c A.x A.cc A.xx A.xc f
theorem wedge_squared (A:Ops V) (f:V):wedgeRadial A (wedgeRadial A f)=0:=square_zero A.w A.x A.ww A.xx A.xw f

theorem d_c_lap (A:Ops V) (f:V):
    exterior A (codiff A f)+codiff A (exterior A f)=lap A f:=by
  have E:exterior A (codiff A f)=∑i:Axis,∑j:Axis,A.w i (A.c j (A.p i (A.p j f))):=by
    simp only [exterior,codiff,compose_apply,map_sum,A.pc]
    exact Finset.sum_comm
  have C:codiff A (exterior A f)=∑i:Axis,∑j:Axis,A.c j (A.w i (A.p i (A.p j f))):=by
    simp only [exterior,codiff,compose_apply,map_sum,A.pw]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    rw [A.pp]
  rw [E,C,lap,compose_apply]
  simp only [←Finset.sum_add_distrib,add_comm (A.w _ (A.c _ _)),A.cw]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj;simp [hj]
  · simp

/-- Cartan formula: dι_x+ι_xd=Euler plus form degree. -/
theorem cartan (A:Ops V) (f:V):
    exterior A (radial A f)+radial A (exterior A f)=euler A f+degree A f:=by
  have E:exterior A (radial A f)=degree A f+
      ∑i:Axis,∑j:Axis,A.x j (A.w i (A.c j (A.p i f))):=by
    simp only [exterior,radial,degree,compose_apply,map_sum,A.pc,A.px,map_add,
      Finset.sum_add_distrib,←A.xc,←A.xw]
    have F:(∑j:Axis,∑i:Axis,A.w i (if i=j then A.c j f else 0))=
        ∑i:Axis,A.w i (A.c i f):=by
      apply Finset.sum_congr rfl;intro j _
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi;simp [hi]
      · simp
    rw [F]
    congr 1
    exact Finset.sum_comm
  have C:radial A (exterior A f)=∑i:Axis,∑j:Axis,A.x j (A.c j (A.w i (A.p i f))):=by
    simp only [exterior,radial,compose_apply,map_sum,←A.xc]
  rw [E,C]
  have Z:(∑i:Axis,∑j:Axis,A.x j (A.w i (A.c j (A.p i f))))+
      (∑i:Axis,∑j:Axis,A.x j (A.c j (A.w i (A.p i f))))=euler A f:=by
    simp only [←Finset.sum_add_distrib,←map_add,add_comm (A.w _ (A.c _ _)),A.cw,euler,compose_apply]
    apply Finset.sum_congr rfl;intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj;simp [hj]
    · simp
  rw [add_assoc,Z,add_comm]
theorem c_radial (A:Ops V) (f:V):codiff A (radial A f)+radial A (codiff A f)=0:=by
  have E:codiff A (radial A f)=∑i:Axis,∑j:Axis,A.x j (A.c i (A.c j (A.p i f))):=by
    simp only [codiff,radial,compose_apply,map_sum,A.pc,A.px,map_add,
      Finset.sum_add_distrib,←A.xc]
    have Z:(∑j:Axis,∑i:Axis,A.c i (if i=j then A.c j f else 0))=0:=by
      apply Finset.sum_eq_zero;intro j _
      rw [Finset.sum_eq_single j]
      · simp [contraction_square]
      · intro i _ hi;simp [hi]
      · simp
    rw [Z,zero_add]
    exact Finset.sum_comm
  have C:radial A (codiff A f)=∑i:Axis,∑j:Axis,A.x j (A.c j (A.c i (A.p i f))):=by
    simp only [codiff,radial,compose_apply,map_sum,←A.xc]
  rw [E,C]
  simp only [←Finset.sum_add_distrib,←map_add,A.cc,map_zero,Finset.sum_const_zero]

theorem pp_x (A:Ops V) (i j:Axis) (f:V):
    A.p i (A.p i (A.x j f))=A.x j (A.p i (A.p i f))+
      if i=j then (2:ℂ) • A.p i f else 0:=by
  by_cases H:i=j
  · subst j
    have H:(2:ℂ) • A.p i f=A.p i f+A.p i f:=two_smul ℂ _
    simp only [A.px,if_pos rfl,map_add]
    exact (add_assoc (A.p i f) (A.p i f) (A.x i (A.p i (A.p i f)))).symm.trans
      ((add_comm (A.p i f+A.p i f) (A.x i (A.p i (A.p i f)))).trans
        (congrArg (fun v:V=>A.x i (A.p i (A.p i f))+v) H.symm))
  · simp [A.px,H]
theorem lap_x (A:Ops V) (j:Axis) (f:V):
    lap A (A.x j f)=A.x j (lap A f)+(2:ℂ) • A.p j f:=by
  simp only [lap,compose_apply,pp_x,Finset.sum_add_distrib,map_sum]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi;simp [hi]
  · simp
theorem lap_c (A:Ops V) (j:Axis) (f:V):
    lap A (A.c j f)=A.c j (lap A f):=by simp only [lap,compose_apply,A.pc,map_sum]
theorem lap_w (A:Ops V) (j:Axis) (f:V):
    lap A (A.w j f)=A.w j (lap A f):=by simp only [lap,compose_apply,A.pw,map_sum]
theorem lap_p (A:Ops V) (j:Axis) (f:V):
    lap A (A.p j f)=A.p j (lap A f):=by
  simp only [lap,compose_apply,map_sum]
  apply Finset.sum_congr rfl;intro i _
  rw [A.pp i j,A.pp i j]
theorem lap_radial (A:Ops V) (f:V):
    lap A (radial A f)=radial A (lap A f)+(2:ℂ) • codiff A f:=by
  simp only [radial,codiff,compose_apply,map_sum,lap_c,lap_x,map_add,map_smul,
    Finset.sum_add_distrib,Finset.smul_sum]
theorem lap_exterior (A:Ops V) (f:V):
    lap A (exterior A f)=exterior A (lap A f):=by
  simp only [exterior,compose_apply,map_sum,lap_w,lap_p]
end D4FluxAmbientFormOscillator
#print axioms AdS4CFT3.D4FluxAmbientFormOscillator.cartan
#print axioms AdS4CFT3.D4FluxAmbientFormOscillator.lap_radial
#print axioms AdS4CFT3.D4FluxAmbientFormOscillator.d_c_lap

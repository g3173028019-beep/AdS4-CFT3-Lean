import AdS4CFT3.D4FluxActualTensorPolynomialTT

/-! # Genuine degree-two tensor harmonics from algebraic ambient Weyl curvature

The lowest internal TT angular modes are not put in through
a representation table. Starting from a concrete complex
algebraic Weyl curvature tensor in eight dimensions, use
T_ij(x)=Σ C_iajb x_a x_b. First- and second-pair
antisymmetry produce exact normal tangency. Pair exchange
produces the symmetry of T, and Ricci tracefreeness gives
both the zero scalar Laplacian and vanishing tensor trace.
The polynomial second derivatives recover the curvature
by the algebraic Bianchi identity, giving an injective
actual curvature-to-TT harmonic construction. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorWeylConstruction
set_option backward.isDefEq.respectTransparency false
open D4FluxAmbientFormOscillator (Axis euler)
open D4FluxActualAmbientExteriorForms (P actual)
open D4FluxActualTensorPolynomialTT
open D4FluxRaritaActualEulerHomogeneity (scalarEuler)
open MvPolynomial
abbrev Curv:=Axis→Axis→Axis→Axis→ℂ
def antisym₁ (W:Curv):Prop:=∀i a j b,W i a j b= -W a i j b
def antisym₂ (W:Curv):Prop:=∀i a j b,W i a j b= -W i a b j
def pairSym (W:Curv):Prop:=∀i a j b,W i a j b=W j b i a
def bianchi (W:Curv):Prop:=∀i a j b,W i a j b+W i j b a+W i b a j=0
def ricci (W:Curv) (i j:Axis):ℂ:=∑a:Axis,W i a j a
def Weyl (W:Curv):Prop:=antisym₁ W∧antisym₂ W∧pairSym W∧bianchi W∧∀i j,ricci W i j=0

def wave (W:Curv):Field:=fun ij=>∑a:Axis,∑b:Axis,C (W ij.1 a ij.2 b)*X a*X b
theorem euler_coord_mul (a:Axis) (f:P):scalarEuler (X a*f)=X a*scalarEuler f+X a*f:=by
  apply scalarEmbed_inj
  rw [←scalarEmbed_euler,←scalarEmbed_X,D4FluxAmbientFormGradeShift.euler_x,
    scalarEmbed_euler,scalarEmbed_X,scalarEmbed_X,map_add]
theorem euler_const (r:ℂ):scalarEuler (C r)=0:=by simp [scalarEuler]
theorem euler_C_mul (r:ℂ) (f:P):scalarEuler (C r*f)=C r*scalarEuler f:=by
  simp only [scalarEuler,pderiv_C_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;ring
theorem euler_X (a:Axis):scalarEuler (X a)=X a:=by
  have E:=euler_coord_mul a (C 1)
  rw [euler_const, mul_zero, zero_add, map_one, mul_one] at E
  exact E
theorem quadratic_hom (r:ℂ) (a b:Axis):scalarEuler (C r*X a*X b)=(2:ℂ) • (C r*X a*X b):=by
  rw [show C r*X a*X b=X b*(C r*X a) by ring,euler_coord_mul,euler_C_mul,euler_X,smul_eq_C_mul]
  norm_num
  simp only [map_ofNat]
  ring
theorem wave_hom (W:Curv) (ij:Axis×Axis):scalarEuler (wave W ij)=(2:ℂ) • wave W ij:=by
  have S (F:Axis→P):scalarEuler (∑a:Axis,F a)=∑a:Axis,scalarEuler (F a):=by
    simp only [scalarEuler,map_sum,Finset.mul_sum]
    exact Finset.sum_comm
  simp only [wave,S,quadratic_hom,Finset.smul_sum]
theorem wave_derivative (W:Curv) (i j c:Axis):
    pderiv c (wave W (i,j))=
      (∑b:Axis,C (W i c j b)*X b)+(∑a:Axis,C (W i a j c)*X a):=by
  simp only [wave,map_sum,pderiv_mul,pderiv_C,pderiv_C_mul,pderiv_X,zero_mul,zero_add,Pi.single_apply,Finset.sum_add_distrib]
  have E (a b:Axis):C (W i a j b)*(if a=c then (1:P) else 0)*X b=
      if a=c then C (W i c j b)*X b else 0:=by
    split_ifs <;>subst_vars <;>simp
  have F (a b:Axis):C (W i a j b)*X a*(if b=c then (1:P) else 0)=
      if b=c then C (W i a j c)*X a else 0:=by
    split_ifs <;>subst_vars <;>simp
  simp only [E,F,Finset.sum_ite_irrel,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const_zero]
theorem wave_second (W:Curv) (i j c d:Axis):
    pderiv d (pderiv c (wave W (i,j)))=C (W i c j d+W i d j c):=by
  rw [wave_derivative]
  simp only [map_add,map_sum,pderiv_C_mul,pderiv_X,Pi.single_apply]
  have E (a:Axis):C (W i c j a)*(if a=d then (1:P) else 0)=
      if a=d then C (W i c j d) else 0:=by
    split_ifs <;>subst_vars <;>simp
  have F (a:Axis):C (W i a j c)*(if a=d then (1:P) else 0)=
      if a=d then C (W i d j c) else 0:=by
    split_ifs <;>subst_vars <;>simp
  simp only [E,F,Finset.sum_ite_eq',Finset.mem_univ,ite_true,map_add]
theorem wave_laplace {W:Curv} (h:Weyl W) (i j:Axis):scalarLap (wave W (i,j))=0:=by
  simp only [scalarLap_apply,wave_second,←map_sum]
  rw [show (∑a:Axis,(W i a j a+W i a j a))=ricci W i j+ricci W i j by simp [ricci,Finset.sum_add_distrib],h.2.2.2.2 i j,zero_add,map_zero]
theorem wave_symmetric {W:Curv} (h:Weyl W):symmetric (wave W):=by
  intro i j
  unfold wave
  simp_rw [h.2.2.1 i]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro a _
  apply Finset.sum_congr rfl;intro b _
  ring
theorem wave_trace {W:Curv} (h:Weyl W):traceField (wave W)=0:=by
  unfold traceField wave
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  have E:(∑i:Axis,C (W i a i b)*X a*X b)=C (ricci W a b)*X a*X b:=by
    unfold ricci
    rw [map_sum,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i _
    rw [h.1 i a i b,h.2.1 a i i b,neg_neg]
  rw [E,h.2.2.2.2 a b,map_zero,zero_mul,zero_mul]
theorem wave_normal {W:Curv} (h:Weyl W) (j:Axis):normal (wave W) j=0:=by
  unfold normal wave
  simp only [Finset.mul_sum]
  let Z:=∑i:Axis,∑a:Axis,∑b:Axis,X i*(C (W i a j b)*X a*X b)
  change Z=0
  have E:Z= -Z:=by
    unfold Z
    conv_lhs => rw [Finset.sum_comm]
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl;intro i _
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl;intro a _
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl;intro b _
    rw [h.1 a i j b,map_neg]
    ring
  have K:(2:P)*Z=0:=by linear_combination E
  exact (mul_eq_zero.mp K).resolve_left (by norm_num)
theorem actual_Weyl_TT {W:Curv} (h:Weyl W):tensorTT 2 (wave W):=by
  refine ⟨?_,wave_symmetric h,wave_trace h,wave_normal h⟩
  rintro ⟨i,j⟩
  exact ⟨wave_hom W _,wave_laplace h i j⟩

theorem recover_derivative {W:Curv} (h:Weyl W) (i a j b:Axis):
    pderiv b (pderiv a (wave W (i,j)))-pderiv b (pderiv i (wave W (a,j)))=C (3*W i a j b):=by
  rw [wave_second,wave_second,←map_sub]
  congr 1
  have E:=h.2.2.2.1 i a j b
  have F:=h.1 a i j b
  have G:=h.2.2.1 a b j i
  have H:=h.1 j i a b
  have J:=h.2.1 i j a b
  have K:=h.2.1 i b j a
  rw [F,G,H,J,K]
  linear_combination -E
theorem wave_injective {W V:Curv} (hW:Weyl W) (hV:Weyl V) (E:wave W=wave V):W=V:=by
  funext i a j b
  have A:=recover_derivative hW i a j b
  have B:=recover_derivative hV i a j b
  rw [E,B] at A
  have H:=MvPolynomial.C_injective Axis ℂ A
  linear_combination -(1/3:ℂ)*H
end D4FluxActualTensorWeylConstruction
#print axioms AdS4CFT3.D4FluxActualTensorWeylConstruction.actual_Weyl_TT
#print axioms AdS4CFT3.D4FluxActualTensorWeylConstruction.wave_injective

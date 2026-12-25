import AdS4CFT3.D4FluxRaritaWeylCliffordAlgebra

/-! # Degree bookkeeping and the tangency map at arbitrary homogeneous rank

Euler commutes with the constant gamma matrices, raises under x
multiplication, and lowers under derivative. A homogeneous monogenic
vector-spinor has its coordinate tangency in degree p+1 and in
ker D³. The first Dirac of this tangency is precisely its gamma trace,
the second is twice its ordinary divergence, and the third vanishes.
These statements derive the natural codomain of the physical map. -/

noncomputable section
namespace AdS4CFT3.D4FluxRaritaPolynomialGrades
open D4FluxRaritaWeylCliffordAlgebra
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
def hom (A:Ops V) (d:ℂ) (f:V):Prop:=Euler A f=d • f
def mono (A:Ops V) (d:ℂ) (f:V):Prop:=hom A d f ∧D A f=0
theorem E_X (A:Ops V) (i:Axis) (f:V):
    Euler A (A.X i f)=A.X i (Euler A f)+A.X i f:=by
  simp only [Euler_apply,A.dX,map_add,Finset.sum_add_distrib, A.XX _ i]
  have E:(∑j:Axis,A.X j (if j=i then f else 0))=A.X i f:=by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h;simp [h]
    · simp
  rw [E,←map_sum]
  abel
theorem E_deriv (A:Ops V) (i:Axis) (f:V):
    Euler A (A.deriv i f)=A.deriv i (Euler A f)-A.deriv i f:=by
  have E:A.deriv i (Euler A f)=A.deriv i f+Euler A (A.deriv i f):=by
    simp only [Euler_apply,map_sum,A.dX,A.dd i,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h;simp [Ne.symm h]
    · simp
  rw [E];abel
theorem E_gamma (A:Ops V) (i:Axis) (f:V):
    Euler A (A.Γ i f)=A.Γ i (Euler A f):=by
  simp only [Euler_apply,A.dΓ,A.XΓ,map_sum]
theorem hom_X {A:Ops V} {d:ℂ} {f:V} (h:hom A d f) (i:Axis):
    hom A (d+1) (A.X i f):=by
  unfold hom at *
  rw [E_X,h,map_smul];module
theorem hom_deriv {A:Ops V} {d:ℂ} {f:V} (h:hom A d f) (i:Axis):
    hom A (d-1) (A.deriv i f):=by
  unfold hom at *
  rw [E_deriv,h,map_smul];module
theorem hom_gamma {A:Ops V} {d:ℂ} {f:V} (h:hom A d f) (i:Axis):
    hom A d (A.Γ i f):=by unfold hom at *;rw [E_gamma,h,map_smul]
theorem hom_sum {A:Ops V} {d:ℂ} {I:Type*} [Fintype I] (f:I→V)
    (h:∀i,hom A d (f i)):hom A d (∑i,f i):=by
  unfold hom at *
  simp only [map_sum,Finset.smul_sum,h]
theorem hom_add {A:Ops V} {d:ℂ} {f g:V} (h:hom A d f) (j:hom A d g):hom A d (f+g):=by
  unfold hom at *;rw [map_add,h,j,smul_add]
theorem hom_sub {A:Ops V} {d:ℂ} {f g:V} (h:hom A d f) (j:hom A d g):hom A d (f-g):=by
  unfold hom at *;rw [map_sub,h,j,smul_sub]
theorem hom_smul {A:Ops V} {d:ℂ} {f:V} (h:hom A d f) (r:ℂ):hom A d (r • f):=by
  unfold hom at *;rw [map_smul,h,smul_comm]
theorem hom_D {A:Ops V} {d:ℂ} {f:V} (h:hom A d f):
    hom A (d-1) (D A f):=by rw [D_apply];exact hom_sum _ fun i=>hom_gamma (hom_deriv h i) i
theorem hom_slash {A:Ops V} {d:ℂ} {f:V} (h:hom A d f):
    hom A (d+1) (slash A f):=by rw [slash_apply];exact hom_sum _ fun i=>hom_X (hom_gamma h i) i
theorem hom_radius {A:Ops V} {d:ℂ} {f:V} (h:hom A d f):
    hom A (d+2) (radius2 A f):=by
  rw [radius2_apply,show d+2=d+1+1 by ring]
  exact hom_sum _ fun i=>hom_X (hom_X h i) i
theorem mono_deriv {A:Ops V} {d:ℂ} {f:V} (h:mono A d f) (i:Axis):
    mono A (d-1) (A.deriv i f):=⟨hom_deriv h.1 i,by rw [D_deriv,h.2,map_zero]⟩
theorem slash_mono (A:Ops V) {d:ℂ} {f:V} (h:mono A d f):
    D A (slash A f)=(8+2*d) • f:=by
  rw [slash_D,h.1,h.2,map_zero,sub_zero];module

theorem hom_tangent {A:Ops V} {d:ℂ} {w:Axis→V} (h:∀i,hom A d (w i)):
    hom A (d+1) (tangency A w):=hom_sum _ fun i=>hom_X (h i) i
theorem D_tangent (A:Ops V) (w:Axis→V) (h:∀i,D A (w i)=0):
    D A (tangency A w)=∑i,A.Γ i (w i):=by
  simp [tangency,map_sum,D_X,h]
theorem D2_tangent (A:Ops V) (w:Axis→V) (h:∀i,D A (w i)=0):
    D A (D A (tangency A w))=(2:ℂ) • (∑i,A.deriv i (w i)):=by
  rw [D_tangent A w h]
  simp [map_sum,D_gamma,h,Finset.smul_sum]
theorem D3_tangent (A:Ops V) (w:Axis→V) (h:∀i,D A (w i)=0):
    D A (D A (D A (tangency A w)))=0:=by
  rw [D2_tangent A w h]
  simp [map_smul,map_sum,D_deriv,h]
end AdS4CFT3.D4FluxRaritaPolynomialGrades
#print axioms AdS4CFT3.D4FluxRaritaPolynomialGrades.D3_tangent

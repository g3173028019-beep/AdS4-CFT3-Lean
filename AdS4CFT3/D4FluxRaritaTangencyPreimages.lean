import AdS4CFT3.D4FluxRaritaPolynomialGrades

/-! # Explicit monogenic vector preimages of all three Fischer pieces

Let d=p and a=2p+6. The following vector fields have zero ambient
Dirac separately on every vector component. Their tangency is
respectively the ordinary monogenic component, slashX times a
monogenic component, and r² times a monogenic component.
The construction preserves the precise homogeneous degree p.
Thus surjectivity of the tangency map is a consequence of the
coordinate Dirac anticommutator, not an assumed SO(8) tensor product. -/

noncomputable section
namespace AdS4CFT3.D4FluxRaritaTangencyPreimages
open D4FluxRaritaWeylCliffordAlgebra D4FluxRaritaPolynomialGrades
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
def a (d:ℂ):ℂ:=6+2*d
def preA (A:Ops V) (d:ℂ) (f:V) (i:Axis):V:=(d+1)⁻¹ • A.deriv i f
def preB (A:Ops V) (d:ℂ) (f:V) (i:Axis):V:=
  (a d/6) • (A.Γ i f-(2/a d) • slash A (A.deriv i f))
def preC (A:Ops V) (d:ℂ) (f:V) (i:Axis):V:=
  (a d/(d+6)) • (A.X i f-(a d)⁻¹ • slash A (A.Γ i f)-
    (a d)⁻¹ • radius2 A (A.deriv i f))

theorem slash_commutes_X (A:Ops V) (i:Axis) (f:V):
    slash A (A.X i f)=A.X i (slash A f):=by
  simp only [slash_apply,←A.XΓ,map_sum]
  apply Finset.sum_congr rfl;intro j _
  rw [A.XX]
theorem radius_commutes_X (A:Ops V) (i:Axis) (f:V):
    radius2 A (A.X i f)=A.X i (radius2 A f):=by
  simp only [radius2_apply,map_sum]
  apply Finset.sum_congr rfl;intro j _
  rw [A.XX j i,A.XX j i] -- move the extra x_i past two factors
theorem preA_mono (A:Ops V) (d:ℂ) (f:V) (h:mono A (d+1) f) (i:Axis):
    mono A d (preA A d f i):=by
  have g:=mono_deriv h i
  rw [show d+1-1=d by ring] at g
  exact ⟨hom_smul g.1 _,by simp [preA,map_smul,g.2]⟩
theorem preA_tangent (A:Ops V) (d:ℂ) (f:V) (h:mono A (d+1) f) (hd:d+1≠0):
    tangency A (preA A d f)=f:=by
  have H:Euler A f=(d+1) • f:=h.1
  simp only [tangency,preA,map_smul,←Finset.smul_sum,←Euler_apply,H,smul_smul,inv_mul_cancel₀ hd,one_smul]

theorem preB_mono (A:Ops V) (d:ℂ) (f:V) (h:mono A d f) (hd:a d≠0) (i:Axis):
    mono A d (preB A d f i):=by
  have g:=mono_deriv h i
  have hS:=hom_slash g.1
  have e:8+2*(d-1)=a d:=by unfold a;ring
  have hs:=slash_mono A g
  rw [e] at hs
  rw [show d-1+1=d by ring] at hS
  constructor
  · exact hom_smul (hom_sub (hom_gamma h.1 i) (hom_smul hS _)) _
  · simp only [preB,map_smul,map_sub,D_gamma,h.2,map_zero,sub_zero,hs,smul_smul]
    rw [show 2/a d*a d=2 by field_simp,sub_self,smul_zero]
theorem preB_tangent (A:Ops V) (d:ℂ) (f:V) (h:mono A d f) (hd:a d≠0):
    tangency A (preB A d f)=slash A f:=by
  have H:Euler A f=d • f:=h.1
  simp only [tangency,preB,map_smul,map_sub,Finset.sum_sub_distrib,←Finset.smul_sum,
    ←slash_apply,←slash_commutes_X,←map_sum,←Euler_apply,H,map_smul]
  have e:(a d/6)*(1-(2/a d)*d)=1:=by
    field_simp [hd]
    unfold a
    ring
  calc
    _=((a d/6)*(1-(2/a d)*d)) • slash A f:=by module
    _=_:=by rw [e,one_smul]

theorem preC_mono (A:Ops V) (d:ℂ) (f:V) (h:mono A (d-1) f) (hd:a d≠0) (i:Axis):
    mono A d (preC A d f i):=by
  have hX:=hom_X h.1 i
  have hS:=hom_slash (hom_gamma h.1 i)
  have hR:=hom_radius (hom_deriv h.1 i)
  rw [show d-1+1=d by ring] at hX hS
  rw [show d-1-1+2=d by ring] at hR
  have e:8+2*(d-1)=a d:=by unfold a;ring
  have H:(D A (slash A (A.Γ i f)))=a d • A.Γ i f-(2:ℂ) • slash A (A.deriv i f):=by
    rw [slash_D,(hom_gamma h.1 i),D_gamma,h.2,map_zero,sub_zero,map_smul]
    rw [←e]
    module
  have R:(D A (radius2 A (A.deriv i f)))=(2:ℂ) • slash A (A.deriv i f):=by
    simp [D_radius,D_deriv,h.2]
  constructor
  · exact hom_smul (hom_sub (hom_sub hX (hom_smul hS _)) (hom_smul hR _)) _
  · simp only [preC,map_smul,map_sub,D_X,h.2,map_zero,add_zero,H,R,smul_sub,smul_smul]
    rw [mul_assoc (a d/(d+6)) (a d)⁻¹ (a d),inv_mul_cancel₀ hd,mul_one]
    abel
theorem preC_tangent (A:Ops V) (d:ℂ) (f:V) (h:mono A (d-1) f)
    (hd:a d≠0) (h6:d+6≠0):
    tangency A (preC A d f)=radius2 A f:=by
  have H:Euler A f=(d-1) • f:=h.1
  simp only [tangency,preC,map_smul,map_sub,Finset.sum_sub_distrib,←Finset.smul_sum,
    ←radius2_apply,←slash_commutes_X,←radius_commutes_X,←map_sum,
    ←slash_apply,slash_square,←Euler_apply,H,map_smul]
  have e:(a d/(d+6))*(1-(a d)⁻¹-(a d)⁻¹*(d-1))=1:=by
    field_simp [hd,h6]
    unfold a
    ring
  calc
    _=((a d/(d+6))*(1-(a d)⁻¹-(a d)⁻¹*(d-1))) • radius2 A f:=by module
    _=_:=by rw [e,one_smul]
end AdS4CFT3.D4FluxRaritaTangencyPreimages
#print axioms AdS4CFT3.D4FluxRaritaTangencyPreimages.preB_tangent
#print axioms AdS4CFT3.D4FluxRaritaTangencyPreimages.preC_tangent

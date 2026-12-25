import AdS4CFT3.D4FluxRaritaTangencyPreimages

/-! # Three-term Fischer decomposition of ker D³ at fixed degree

The image of the vector tangency map is neither all spinor
polynomials nor just ordinary harmonic spinors. It is the direct sum
of M_(p+1), slashX M_p and r² M_(p−1). The explicit extraction maps
are linear: first C=(D²F)/(2(2p+6)), then subtract r²C; next
B=D(F−r²C)/(8+2p); and finally A=F−r²C−slashX B.
The coefficients are forced by the actual Dirac relations.
Uniqueness follows by applying D², then D; the preimage maps from
the previous module now prove surjectivity onto all of ker D³. -/

noncomputable section
namespace AdS4CFT3.D4FluxRaritaCubicFischerSplit
open D4FluxRaritaWeylCliffordAlgebra D4FluxRaritaPolynomialGrades
open D4FluxRaritaTangencyPreimages
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
def Cpart (A:Ops V) (d:ℂ) (f:V):V:=(2*a d)⁻¹ • D A (D A f)
def rest (A:Ops V) (d:ℂ) (f:V):V:=f-radius2 A (Cpart A d f)
def Bpart (A:Ops V) (d:ℂ) (f:V):V:=(8+2*d)⁻¹ • D A (rest A d f)
def Apart (A:Ops V) (d:ℂ) (f:V):V:=rest A d f-slash A (Bpart A d f)

theorem radius_D2 (A:Ops V) (d:ℂ) (f:V) (h:mono A (d-1) f):
    D A (D A (radius2 A f))=(2*a d) • f:=by
  rw [D_radius,h.2,map_zero,add_zero,map_smul,slash_mono A h]
  rw [smul_smul]
  congr 1;unfold a;ring
theorem C_mono (A:Ops V) (d:ℂ) (f:V) (h:hom A (d+1) f)
    (hz:D A (D A (D A f))=0):mono A (d-1) (Cpart A d f):=by
  have hh:=hom_D (hom_D h)
  rw [show d+1-1-1=d-1 by ring] at hh
  exact ⟨hom_smul hh _,by simp [Cpart,map_smul,hz]⟩
theorem rest_hom (A:Ops V) (d:ℂ) (f:V) (h:hom A (d+1) f)
    (hz:D A (D A (D A f))=0):hom A (d+1) (rest A d f):=by
  have hh:=hom_radius (C_mono A d f h hz).1
  rw [show d-1+2=d+1 by ring] at hh
  exact hom_sub h hh
theorem rest_harmonic (A:Ops V) (d:ℂ) (f:V) (h:hom A (d+1) f)
    (hz:D A (D A (D A f))=0) (hd:a d≠0):
    D A (D A (rest A d f))=0:=by
  rw [rest,map_sub,map_sub,radius_D2 A d _ (C_mono A d f h hz),Cpart,smul_smul]
  rw [mul_inv_cancel₀ (mul_ne_zero (by norm_num: (2:ℂ)≠0) hd),one_smul,sub_self]
theorem B_mono (A:Ops V) (d:ℂ) (f:V) (h:hom A (d+1) f)
    (hz:D A (D A (D A f))=0) (hd:a d≠0):mono A d (Bpart A d f):=by
  have hh:=hom_D (rest_hom A d f h hz)
  rw [show d+1-1=d by ring] at hh
  exact ⟨hom_smul hh _,by simp [Bpart,map_smul,rest_harmonic A d f h hz hd]⟩
theorem A_mono (A:Ops V) (d:ℂ) (f:V) (h:hom A (d+1) f)
    (hz:D A (D A (D A f))=0) (hd:a d≠0) (h8:8+2*d≠0):
    mono A (d+1) (Apart A d f):=by
  have hh:=B_mono A d f h hz hd
  exact ⟨hom_sub (rest_hom A d f h hz) (hom_slash hh.1),by
    rw [Apart,map_sub,slash_mono A hh,Bpart,smul_smul,mul_inv_cancel₀ h8,one_smul,sub_self]⟩
theorem reconstruction (A:Ops V) (d:ℂ) (f:V):
    Apart A d f+slash A (Bpart A d f)+radius2 A (Cpart A d f)=f:=by
  unfold Apart rest;abel
theorem unique (A:Ops V) (d:ℂ) (u v w:V)
    (hu:mono A (d+1) u) (hv:mono A d v) (hw:mono A (d-1) w)
    (hd:a d≠0) (h8:8+2*d≠0):
    let f:=u+slash A v+radius2 A w
    Cpart A d f=w ∧Bpart A d f=v ∧Apart A d f=u:=by
  dsimp only
  have Hc:Cpart A d (u+slash A v+radius2 A w)=w:=by
    rw [Cpart,map_add,map_add,map_add,map_add,hu.2,map_zero,slash_mono A hv,
      map_smul,hv.2,smul_zero,zero_add,zero_add,radius_D2 A d w hw,
      smul_smul,inv_mul_cancel₀ (mul_ne_zero (by norm_num: (2:ℂ)≠0) hd),one_smul]
  have Hr:rest A d (u+slash A v+radius2 A w)=u+slash A v:=by rw [rest,Hc,add_sub_cancel_right]
  have Hb:Bpart A d (u+slash A v+radius2 A w)=v:=by
    rw [Bpart,Hr,map_add,hu.2,zero_add,slash_mono A hv,smul_smul,inv_mul_cancel₀ h8,one_smul]
  exact ⟨Hc,Hb,by rw [Apart,Hr,Hb,add_sub_cancel_right]⟩

/-- A preimage of any cubic-monogenic degree p+1 field. This is
a constructive, degree-preserving vector field, not choice of some
polarization in a decomposed representation. -/
def lift (A:Ops V) (d:ℂ) (f:V) (i:Axis):V:=
  preA A d (Apart A d f) i+preB A d (Bpart A d f) i+preC A d (Cpart A d f) i
theorem lift_is_mono (A:Ops V) (d:ℂ) (f:V) (h:hom A (d+1) f)
    (hz:D A (D A (D A f))=0) (hd:a d≠0) (h8:8+2*d≠0) (i:Axis):
    mono A d (lift A d f i):=by
  have ha:=preA_mono A d _ (A_mono A d f h hz hd h8) i
  have hb:=preB_mono A d _ (B_mono A d f h hz hd) hd i
  have hc:=preC_mono A d _ (C_mono A d f h hz) hd i
  exact ⟨hom_add (hom_add ha.1 hb.1) hc.1,by simp [lift,map_add,ha.2,hb.2,hc.2]⟩
theorem lift_tangent (A:Ops V) (d:ℂ) (f:V) (h:hom A (d+1) f)
    (hz:D A (D A (D A f))=0) (hd:a d≠0) (h8:8+2*d≠0)
    (h1:d+1≠0) (h6:d+6≠0):tangency A (lift A d f)=f:=by
  have ha:=preA_tangent A d _ (A_mono A d f h hz hd h8) h1
  have hb:=preB_tangent A d _ (B_mono A d f h hz hd) hd
  have hc:=preC_tangent A d _ (C_mono A d f h hz) hd h6
  unfold tangency at ha hb hc
  simp only [tangency,lift,map_add,Finset.sum_add_distrib,ha,hb,hc,reconstruction]
end AdS4CFT3.D4FluxRaritaCubicFischerSplit
#print axioms AdS4CFT3.D4FluxRaritaCubicFischerSplit.unique
#print axioms AdS4CFT3.D4FluxRaritaCubicFischerSplit.lift_tangent

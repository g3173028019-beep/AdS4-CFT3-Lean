import AdS4CFT3.CP2ChargedBand
import AdS4CFT3.CP2FormPairs
/-! Actual sphere-measure adjunction for charged spinor partners. At nonzero
charge the neutral Killing-field formula misses a radial term, which cancels
only after horizontal contraction. -/
noncomputable section
namespace AdS4CFT3.CP2ChargedPairs
open CP2OneForm CP2FormAdjoint CP2ChargedBand CP2FormPairs
open CP2FormBand (Bi H)
open ProjectiveSphere ProjectiveSectionL2 ProjectiveBiform ProjectiveBochner MvPolynomial
theorem expand {p q:ℕ} {f:CP2OneForm.P} (h:f∈Bi p q) (i:Fin 3):
  grad p f i=(∑j,w j*L j i f)+((q:ℂ)-p) • (w i*f):=by
 have E:=euW h;simp only [Fin.sum_univ_three] at E
 simp [L,grad,rho,mixedRadius,Fin.sum_univ_three,MvPolynomial.smul_eq_C_mul]
 linear_combination (w i)*E
theorem divergence {a b:ℕ} (v:V) (hv:∀i,v i∈Bi a b) (hz:radial v=0):
 (∑i,∑j,L i j (z j*v i))= -rho*T v:=by
 have J (i:Fin 3):(∑j,L i j (z j*v i))=((a:CP2OneForm.P)+3)*z i*v i-rho*dw i (v i):=by
  have U:=euZ (hv i);simp only [Fin.sum_univ_three] at U
  simp [L,pderiv_mul,pderiv_X,Pi.single_apply,rho,mixedRadius,Fin.sum_univ_three]
  linear_combination (z i)*U
 simp_rw [J]
 simp only [radial,Fin.sum_univ_three] at hz
 simp only [T,Fin.sum_univ_three];linear_combination ((a:CP2OneForm.P)+3)*hz
theorem correction (c:ℂ) (f:CP2OneForm.P) (v:V) (hz:radial v=0):
 (∑i,Pinner (c • (w i*f)) (v i))=0:=by
 have h (i:Fin 3):Pinner (c • (w i*f)) (v i)=star c*Pinner (w i*f) (v i):=by
  simp [Pinner,inner_smul_left]
 simp_rw [h,move_w];rw [←Finset.mul_sum,←PsumR]
 change star c*Pinner f (radial v)=0;rw [hz];simp [Pinner]
theorem adj {p q a b:ℕ} {f:CP2OneForm.P} (hf:f∈Bi p q) (v:V)
 (hv:∀i,v i∈Bi a b) (hz:radial v=0):Vinner (grad p f) v= -Pinner f (T v):=by
 have A (u t s:CP2OneForm.P):Pinner (u+t) s=Pinner u s+Pinner t s:=by simp [Pinner,inner_add_left]
 rw [Vinner];simp_rw [expand hf,A];rw [Finset.sum_add_distrib,correction _ _ _ hz,add_zero]
 simp_rw [PsumL,move_w,Ladjoint,←PsumR]
 rw [divergence v hv hz,neg_mul];change Pinner f (-(rho*T v))=_
 change inner ℂ (poly 2 f) (poly 2 (-(rho*T v)))=_
 rw [map_neg,inner_neg_right];congr 1;congr 1
 change embed 2 (spherePoly 2 (rho*T v))=_
 rw [map_mul,sphere_radius_one,one_mul];rfl
theorem G_pair {p q:ℕ} (f:Bi p q) {a b:ℕ} (g:H (a+1) b):
 Vinner (grad p f.val) (grad (a+1) g.val.val)=((a:ℂ)+1)*(b+2)*Pinner f.val g.val.val:=by
 rw [adj f.property _ (gmem a b g.val) (grad_horizontal g.val.property),gsing]
 have E: -(((a+1:ℕ):CP2OneForm.P)*(b+2))*g.val.val=(-((a:ℂ)+1)*(b+2)) • g.val.val:=by
  simp only [MvPolynomial.smul_eq_C_mul,map_neg,map_mul,map_add,map_one,map_natCast,map_ofNat];push_cast;ring
 rw [E];simp [Pinner,inner_smul_right];ring
theorem C_pair (f:CP2OneForm.P) {a b:ℕ} (g:H a b):
 Vinner (curl f) (curl g.val.val)=((a:ℂ)+2)*b*Pinner f g.val.val:=by
 rw [curl_adj,csing]
 have E: -(((a:CP2OneForm.P)+2)*b)*g.val.val=(-((a:ℂ)+2)*b) • g.val.val:=by
  simp only [MvPolynomial.smul_eq_C_mul,map_neg,map_mul,map_add,map_one,map_natCast,map_ofNat];push_cast;ring
 rw [E];simp [Pinner,inner_smul_right];ring
theorem orthogonal {p q:ℕ} (f:Bi p q) {a b:ℕ} (g:Bi a (b+1)):
 Vinner (grad p f.val) (curl g.val)=0:=by
 rw [adj f.property _ (cmem a b g) (curl_horizontal _),Tcurl];simp [Pinner]
end AdS4CFT3.CP2ChargedPairs
#print axioms AdS4CFT3.CP2ChargedPairs.G_pair
#print axioms AdS4CFT3.CP2ChargedPairs.orthogonal

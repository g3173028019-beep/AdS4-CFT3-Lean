import AdS4CFT3.CP2FormAdjoint
import AdS4CFT3.CP2FormBand
/-! Integration by parts and exact norms of the two projective
one-form families. The pairing is the genuine angular L² pairing
of horizontal Hopf coefficients, component by component. -/
noncomputable section
namespace AdS4CFT3.CP2FormPairs
open CP2OneForm CP2FormAdjoint CP2FormBand ProjectiveSphere ProjectiveSectionL2
open ProjectiveBiform ProjectiveBochner MvPolynomial MeasureTheory SphereHilbertCasimir
def Vinner (v u:V):ℂ:=∑i,Pinner (v i) (u i)
theorem move_w (j:Fin 3) (p q:CP2OneForm.P):Pinner (w j*p) q=Pinner p (z j*q):=by
 change cPair _ (spherePoly 2 (w j*p)) (spherePoly 2 q)=cPair _ (spherePoly 2 p) (spherePoly 2 (z j*q))
 rw [cPair_integral,cPair_integral];apply integral_congr_ae;filter_upwards with x
 simp only [map_mul,ContinuousMap.mul_apply,spherePoly_apply,mixedEval,eval_X,
   Sum.elim_inl,Sum.elim_inr,RCLike.inner_apply,star_mul,star_star,Complex.star_def,Complex.conj_conj];ring
theorem gradsum {p:ℕ} {f:CP2OneForm.P} (h:f∈Bi p p) (i:Fin 3):
 grad p f i=∑j,w j*L j i f:=by
 have E:=euW h;simp only [Fin.sum_univ_three] at E
 simp [L,grad,rho,mixedRadius,Fin.sum_univ_three];linear_combination (w i)*E
theorem adj_sum {m:ℕ} (v:V) (hv:∀i,v i∈Bi m (m+1)) (hz:radial v=0):
 (∑i,∑j,L i j (z j*v i))= -rho*T v:=by
 have J (i:Fin 3):(∑j,L i j (z j*v i))=((m:CP2OneForm.P)+3)*z i*v i-rho*dw i (v i):=by
  have U:=euZ (hv i);simp only [Fin.sum_univ_three] at U
  simp [L,pderiv_mul,pderiv_X,Pi.single_apply,rho,mixedRadius,Fin.sum_univ_three]
  linear_combination (z i)*U
 simp_rw [J]
 simp only [radial,Fin.sum_univ_three] at hz
 simp only [T,Fin.sum_univ_three];linear_combination ((m:CP2OneForm.P)+3)*hz
theorem PsumR {ι:Type*} [Fintype ι] (p:CP2OneForm.P) (u:ι→CP2OneForm.P):Pinner p (∑i,u i)=∑i,Pinner p (u i):=by simp [Pinner,inner_sum]
theorem PsumL {ι:Type*} [Fintype ι] (u:ι→CP2OneForm.P) (q:CP2OneForm.P):Pinner (∑i,u i) q=∑i,Pinner (u i) q:=by simp [Pinner,sum_inner]
theorem grad_adj {p m:ℕ} {f:CP2OneForm.P} (hf:f∈Bi p p) (v:V)
 (hv:∀i,v i∈Bi m (m+1)) (hz:radial v=0):Vinner (grad p f) v= -Pinner f (T v):=by
 rw [Vinner];simp_rw [gradsum hf,PsumL,move_w,Ladjoint,←PsumR]
 rw [adj_sum v hv hz,neg_mul];change Pinner f (-(rho*T v))=_
 change inner ℂ (poly 2 f) (poly 2 (-(rho*T v)))=_
 rw [map_neg,inner_neg_right];congr 1;congr 1
 change embed 2 (spherePoly 2 (rho*T v))=_
 rw [map_mul,sphere_radius_one,one_mul];rfl
theorem curl_adj (f:CP2OneForm.P) (v:V):Vinner (curl f) v= -Pinner f (S v):=by
 rw [Vinner,Fin.sum_univ_three]
 change Pinner (O true true 1 2 f) (v 0)+Pinner (O true true 2 0 f) (v 1)+Pinner (O true true 0 1 f) (v 2)=_
 rw [ambient_adjoint,ambient_adjoint,ambient_adjoint]
 have E:O false false 1 2 (v 0)+O false false 2 0 (v 1)+O false false 0 1 (v 2)=S v:=by
  simp [O,CP2FormAdjoint.coord,der,S];ring
 rw [←E];simp [Pinner,inner_add_right];ring
theorem cross {p:ℕ} {f:CP2OneForm.P} (hf:f∈Bi p p) (j:ℕ) (g:Bi j (j+3)):
 Vinner (grad p f) (curl g.val)=0:=by
 rw [grad_adj hf (curl g.val) (curl_mem j g) (curl_horizontal _),Tcurl];simp [Pinner]
theorem scalar_pair {p:ℕ} {f:CP2OneForm.P} (hf:f∈Bi p p) (m:ℕ) (q:CP2FormBand.H (m+1) (m+1)):
 Vinner (grad p f) (grad (m+1) q.val.val)=((m:ℂ)+1)*(m+3)*Pinner f q.val.val:=by
 rw [grad_adj hf _ (grad_mem m q.val) (grad_horizontal q.val.property),(scalar_singular (m+1) q).1]
 have H: -(((m+1:ℕ):CP2OneForm.P)*((m+1:ℕ)+2))*q.val.val=
     (-((m:ℂ)+1)*(m+3)) • q.val.val:=by simp only [MvPolynomial.smul_eq_C_mul,map_neg,map_mul,map_add,map_natCast,map_one,map_ofNat];push_cast;ring
 rw [H];simp [Pinner,inner_smul_right];ring
theorem primitive_pair (f:CP2OneForm.P) (j:ℕ) (g:CP2FormBand.H j (j+3)):
 Vinner (curl f) (curl g.val.val)=((j:ℂ)+2)*(j+3)*Pinner f g.val.val:=by
 rw [curl_adj,(primitive_singular j g).2]
 have H: -(((j:CP2OneForm.P)+2)*(j+3))*g.val.val=(-((j:ℂ)+2)*(j+3)) • g.val.val:=by
  simp only [MvPolynomial.smul_eq_C_mul,map_neg,map_mul,map_add,map_natCast,map_ofNat];ring
 rw [H];simp [Pinner,inner_smul_right];ring
end AdS4CFT3.CP2FormPairs
#print axioms AdS4CFT3.CP2FormPairs.scalar_pair
#print axioms AdS4CFT3.CP2FormPairs.primitive_pair
#print axioms AdS4CFT3.CP2FormPairs.cross

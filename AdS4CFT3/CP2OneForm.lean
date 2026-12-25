import AdS4CFT3.ProjectiveSectionDifferential
/-! Polynomial one-forms on CP².  A projective (1,0)-form is represented
by vᵢ dzᵢ with z·v=0 and coefficient Hopf charge −1 on the unit S⁵.
Grad and curl create the scalar and primitive sectors, respectively.
The formulas operate on ordinary mixed polynomials: in particular no
spin, Laplacian or frequency labels are built into curl or divergence. -/
noncomputable section
namespace AdS4CFT3.CP2OneForm
open ProjectiveBiform ProjectiveSectionDifferential MvPolynomial
abbrev P:=MixedPolynomial 2
abbrev V:=Fin 3→P
abbrev z (i:Fin 3):P:=X (.inl i)
abbrev w (i:Fin 3):P:=X (.inr i)
abbrev dz (i:Fin 3):=pderiv (R:=ℂ) (Sum.inl (β:=Fin 3) i)
abbrev dw (i:Fin 3):=pderiv (R:=ℂ) (Sum.inr (α:=Fin 3) i)
abbrev rho:P:=mixedRadius 2
def radial (v:V):P:=∑i,z i*v i
def grad (p:ℕ) (f:P):V:=fun i=>rho*dz i f-(p:P)*w i*f
def curl (g:P):V:=![z 1*dw 2 g-z 2*dw 1 g,z 2*dw 0 g-z 0*dw 2 g,z 0*dw 1 g-z 1*dw 0 g]
def T (v:V):P:=∑i,dw i (v i)
def S (v:V):P:=w 0*(dz 1 (v 2)-dz 2 (v 1))+w 1*(dz 2 (v 0)-dz 0 (v 2))+w 2*(dz 0 (v 1)-dz 1 (v 0))
theorem euZ {p q:ℕ} {f:P} (h:f∈biSpace 2 p q): (∑i,z i*dz i f)=(p:P)*f:=by
 simpa [eu,nsmul_eq_mul] using (eulers 2 h).1
theorem euW {p q:ℕ} {f:P} (h:f∈biSpace 2 p q): (∑i,w i*dw i f)=(q:P)*f:=by
 simpa [eu,nsmul_eq_mul] using (eulers 2 h).2
theorem euZd {p q:ℕ} {f:P} (h:f∈biSpace 2 p q) (k:Fin 3):
 (∑i,z i*dz i (dw k f))=(p:P)*dw k f:=by
 have H:=congrArg (dw k) (euZ h)
 simp only [map_sum,pderiv_mul,pderiv_X,Pi.single_apply,reduceCtorEq,if_false,mul_zero,
    zero_mul,add_zero,zero_add,Derivation.map_natCast] at H
 simpa only [pderiv_comm (Sum.inr (α:=Fin 3) k)] using H
theorem grad_horizontal {p q:ℕ} {f:P} (h:f∈biSpace 2 p q):radial (grad p f)=0:=by
 simp only [radial,grad];simp_rw [mul_sub];rw [Finset.sum_sub_distrib]
 have A:(∑i,z i*(rho*dz i f))=rho*∑i,z i*dz i f:=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
 have B:(∑i,z i*((p:P)*w i*f))=(p:P)*rho*f:=by
  change _=(p:P)*(∑i,z i*w i)*f
  rw [Finset.mul_sum,Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;ring
 rw [A,B,euZ h];ring
theorem curl_horizontal (g:P):radial (curl g)=0:=by simp [radial,curl,Fin.sum_univ_three];ring
theorem Tcurl (f:P):T (curl f)=0:=by
 simp [T,curl,Fin.sum_univ_three,dw,pderiv_mul,pderiv_X,Pi.single_apply,pderiv_comm] <;> ring
theorem Sgrad (p:ℕ) (f:P):S (grad p f)=0:=by
 simp [S,grad,dz,pderiv_mul,(pderiv_mixedRadius 2 _).1,pderiv_X,Pi.single_apply,
   pderiv_comm] <;> ring
theorem Tgrad {p q:ℕ} {f:P} (h:f∈biSpace 2 p q):T (grad p f)=
 rho*mixedTrace 2 f-(p:P)*(q+2)*f:=by
 have A:=euZ h;have B:=euW h
 simp only [Fin.sum_univ_three] at A B
 simp only [T,grad,Fin.sum_univ_three,map_sub,pderiv_mul,(pderiv_mixedRadius 2 _).2,
  pderiv_X_self,Derivation.map_natCast,zero_mul,add_zero,zero_add,mul_one,mixedTrace_apply]
 rw [Fin.sum_univ_three (f:=fun i:Fin 3=>dz i (dw i f))]
 simp only [dw,dz,pderiv_comm (Sum.inr (α:=Fin 3) _)]
 linear_combination A-(p:P)*B
theorem Scurl {p q:ℕ} {f:P} (h:f∈biSpace 2 p q): S (curl f)=
 rho*mixedTrace 2 f-(p+2:P)*q*f:=by
 have A:=euZd h 0;have B:=euZd h 1;have C:=euZd h 2;have Q:=euW h
 simp only [Fin.sum_univ_three] at A B C Q
 simp [S,curl,dz,dw,pderiv_mul,pderiv_X,Pi.single_apply,rho,mixedRadius,mixedTrace_apply,
  Fin.sum_univ_three] 
 linear_combination -(w 0)*A-(w 1)*B-(w 2)*C-((p:P)+2)*Q
theorem scalar_singular (p:ℕ) (f:harmonicBiforms 2 p p):
  T (grad p f.val.val) = -((p:P)*(p+2))*f.val.val ∧ S (grad p f.val.val)=0:=by
 refine ⟨?_,Sgrad _ _⟩;rw [Tgrad f.val.property,show mixedTrace 2 f.val.val=0 from f.property];ring
theorem primitive_singular (j:ℕ) (g:harmonicBiforms 2 j (j+3)):
  T (curl g.val.val)=0 ∧ S (curl g.val.val) = -(((j:P)+2)*(j+3))*g.val.val:=by
 refine ⟨Tcurl _,?_⟩;rw [Scurl g.val.property,show mixedTrace 2 g.val.val=0 from g.property];push_cast;ring
end AdS4CFT3.CP2OneForm
#print axioms AdS4CFT3.CP2OneForm.scalar_singular
#print axioms AdS4CFT3.CP2OneForm.primitive_singular

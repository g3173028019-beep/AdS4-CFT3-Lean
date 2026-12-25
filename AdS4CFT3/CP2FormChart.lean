import AdS4CFT3.CP2OneForm
/-! Actual affine Fubini–Study chart. x,y denote the complexified
holomorphic and antiholomorphic coordinates; the physical slice is y=conj x.
The four first-order polynomial maps are identified with ∂, its metric
adjoint and the top-form trivialization. No Laplace eigenvalue is used. -/
noncomputable section
namespace AdS4CFT3.CP2FormChart
open CP2OneForm ProjectiveBiform MvPolynomial
abbrev A:=Fin 2→ℂ
def coords (x y:A):MixedIndex 2→ℂ:=Sum.elim ![1,x 0,x 1] ![1,y 0,y 1]
abbrev ev (x y:A):P→+*ℂ:=eval (coords x y)
def r (x y:A):ℂ:=1+x 0*y 0+x 1*y 1
theorem radius (x y:A):ev x y rho=r x y:=by simp [ev,coords,r,rho,mixedRadius,Fin.sum_univ_three]
def jet (j:MixedIndex 2) (k:ℕ) (p:P):P:=rho*pderiv j p-(k:P)*pderiv j rho*p
/-- Independent complex derivatives become Wirtinger operators after
restriction to the conjugate slice. -/
private theorem curve (p:P) (a b:MixedIndex 2→ℂ):
 HasDerivAt (fun t:ℂ=>eval (fun j=>a j+t*b j) p) (∑j,b j*eval a (pderiv j p)) 0:=by
 classical
 induction p using MvPolynomial.induction_on with
 | C c=>simp only [pderiv_C,map_zero,mul_zero,Finset.sum_const_zero,eval_C];exact hasDerivAt_const _ _
 | add p q hp hq=>simp only [map_add,mul_add,Finset.sum_add_distrib];exact hp.add hq
 | mul_X p i hp=>
   have di:HasDerivAt (fun t:ℂ=>a i+t*b i) (b i) 0:=by simpa using ((hasDerivAt_id (0:ℂ)).mul_const (b i)).const_add (a i)
   have h:=hp.mul di
   simp only [zero_mul,add_zero,map_mul,eval_X,pderiv_mul,map_add,mul_add,Finset.sum_add_distrib] at *
   convert h using 1
   · funext t;dsimp;ring
   · simp [pderiv_X,Pi.single_apply,Finset.sum_ite_eq,←Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm] <;> simp [mul_add,Finset.mul_sum]
set_option backward.isDefEq.respectTransparency.types false in
theorem derivative (p:P) (a:MixedIndex 2→ℂ) (j:MixedIndex 2) (k:ℕ) (hr:eval a rho≠0):
 HasDerivAt (fun t:ℂ=>let u:=fun i=>a i+t*(if j=i then 1 else 0:ℂ); eval u p/(eval u rho)^k)
 (eval a (jet j k p)/(eval a rho)^(k+1)) 0:=by
 let b:MixedIndex 2→ℂ:=fun i=>if j=i then 1 else 0
 have H (f:P):HasDerivAt (fun t:ℂ=>eval (fun i=>a i+t*b i) f) (eval a (pderiv j f)) 0:=by
   simpa [b,ite_mul,Finset.sum_ite_eq] using curve f a b
 cases k with
 | zero=>simpa [jet,hr,b] using H p
 | succ k=>
   have hr':(eval (fun i=>a i+0*b i) rho)^(k+1)≠0:=by simpa using pow_ne_zero (k+1) hr
   convert (H p).div ((H rho).pow (k+1)) hr' using 1
   change eval a (jet j (k+1) p)/(eval a rho)^(k+1+1)=_
   simp [jet,Pi.pow_apply,Pi.mul_apply,pow_succ,map_add,hr] <;> field_simp [hr,pow_ne_zero k hr] <;> ring
def ez (x y:A) (k:ℕ) (p:P) (i:Fin 2):ℂ:=ev x y (jet (.inl i.succ) k p)
def ew (x y:A) (k:ℕ) (p:P) (i:Fin 2):ℂ:=ev x y (jet (.inr i.succ) k p)
theorem ez_formula (x y:A) (k:ℕ) (p:P) (i:Fin 2):
 ez x y k p i=r x y*ev x y (dz i.succ p)-(k:ℂ)*y i*ev x y p:=by
 fin_cases i <;> simp [ez,jet,(pderiv_mixedRadius 2 _).1,ev,coords,r,rho,mixedRadius,Fin.sum_univ_three]
theorem ew_formula (x y:A) (k:ℕ) (p:P) (i:Fin 2):
 ew x y k p i=r x y*ev x y (dw i.succ p)-(k:ℂ)*x i*ev x y p:=by
 fin_cases i <;> simp [ew,jet,(pderiv_mixedRadius 2 _).2,ev,coords,r,rho,mixedRadius,Fin.sum_univ_three]
def raise (x y u:A) (i:Fin 2):ℂ:=u i+x i*(y 0*u 0+y 1*u 1)
/-- gⁱʲ/ρ = δᵢⱼ + xᵢ yⱼ; gᵢⱼ=(ρδᵢⱼ−yᵢxⱼ)/ρ². -/
theorem inverse_metric (x y u:A) (i:Fin 2):r x y*raise x y u i-
 x i*(y 0*raise x y u 0+y 1*raise x y u 1)=r x y*u i:=by fin_cases i <;> simp [r,raise] <;> ring
theorem grad_chart (x y:A) (k:ℕ) (p:P) (i:Fin 2):ev x y (grad k p i.succ)=ez x y k p i:=by
 simp only [ez,jet,grad,(pderiv_mixedRadius 2 _).1]
theorem divergence_chart (x y:A) (m:ℕ) (v:V) (hv:∀i,v i∈biSpace 2 m (m+1)) (hz:radial v=0):
  raise x y (ew x y (m+1) (v 1)) 0+raise x y (ew x y (m+1) (v 2)) 1=r x y*ev x y (T v):=by
  have U:=congrArg (ev x y) (euW (hv 1));have Vv:=congrArg (ev x y) (euW (hv 2))
  have Z:=congrArg (ev x y) (congrArg (dw 0) hz)
  simp [T,radial,Fin.sum_univ_three,pderiv_mul,pderiv_X,Pi.single_apply,ev,coords] at U Vv Z ⊢
  simp [raise,ew_formula,r,ev,coords]
  linear_combination (x 0*(1+x 0*y 0+x 1*y 1))*U+(x 1*(1+x 0*y 0+x 1*y 1))*Vv-(1+x 0*y 0+x 1*y 1)*Z
theorem exterior_chart (x y:A) (m:ℕ) (v:V) (hv:∀i,v i∈biSpace 2 m (m+1)) (hz:radial v=0):
  ez x y (m+1) (v 2) 0-ez x y (m+1) (v 1) 1=ev x y (S v):=by
  have U:=congrArg (ev x y) (euZ (hv 1));have Vv:=congrArg (ev x y) (euZ (hv 2))
  have Z1:=congrArg (ev x y) (congrArg (dz 1) hz);have Z2:=congrArg (ev x y) (congrArg (dz 2) hz)
  simp [S,radial,Fin.sum_univ_three,pderiv_mul,pderiv_X,Pi.single_apply,ev,coords] at U Vv Z1 Z2 ⊢
  simp [ez_formula,r,ev,coords]
  linear_combination -(y 1)*U+(y 0)*Vv+(y 1)*Z1-(y 0)*Z2
theorem top_adjoint_chart (x y:A) (p:ℕ) (f:P) (hf:f∈biSpace 2 p (p+3)):
 (-raise x y (ew x y (p+3) f) 1=r x y*ev x y (curl f 1)) ∧
 ( raise x y (ew x y (p+3) f) 0=r x y*ev x y (curl f 2)):=by
  have H:=congrArg (ev x y) (euW hf)
  simp [curl,Fin.sum_univ_three,ev,coords] at H ⊢
  simp [raise,ew_formula,r,ev,coords]
  constructor
  · linear_combination -(x 1*(1+x 0*y 0+x 1*y 1))*H
  · linear_combination (x 0*(1+x 0*y 0+x 1*y 1))*H
end AdS4CFT3.CP2FormChart
#print axioms AdS4CFT3.CP2FormChart.derivative
#print axioms AdS4CFT3.CP2FormChart.exterior_chart
#print axioms AdS4CFT3.CP2FormChart.top_adjoint_chart

import AdS4CFT3.CP2FormChart
/-! Chern-covariant Dolbeault operators on the charged spinor line sectors.
We use complex conjugates of (0,q)-spinors with O(-n): these are holomorphic
covectors with O(n). A bidegree-(p,q) coefficient in the holomorphic frame
is f/rho^q, with p-q=n. Its Chern derivative adds -n ∂log(rho);
this distinction is essential at charges one and two. -/
noncomputable section
namespace AdS4CFT3.CP2ChargedChart
open CP2OneForm CP2FormChart ProjectiveBiform MvPolynomial
theorem chern_numerator (x y:A) (q n:ℕ) (p:P) (i:Fin 2) :
   ez x y q p i-(n:ℂ)*y i*ev x y p = ev x y (grad (q+n) p i.succ) := by
 rw [grad_chart,ez_formula,ez_formula];push_cast;ring
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 700000 in
theorem chern_deriv (x y:A) (q n:ℕ) (p:P) (i:Fin 2) (hr:r x y≠0) :
   deriv (fun t:ℂ=>let a:=fun j=>coords x y j+t*(if (.inl i.succ : MixedIndex 2)=j then 1 else 0)
                    ; eval a p/(eval a rho)^q) 0 -
   n*y i/(r x y)*(ev x y p/(r x y)^q) =
   ev x y (grad (q+n) p i.succ)/(r x y)^(q+1) := by
 have R : eval (coords x y) rho = r x y := radius x y
 have H:=CP2FormChart.derivative p (coords x y) (.inl i.succ) q (R.symm ▸ hr)
 rw [H.deriv,R];change ez x y q p i/(r x y)^(q+1)-_=_
 rw [←chern_numerator];field_simp [hr,pow_ne_zero q hr];ring
theorem divergence_chart (x y:A) (a b:ℕ) (v:V) (hv:∀i,v i∈biSpace 2 a b) (hz:radial v=0):
  raise x y (ew x y b (v 1)) 0+raise x y (ew x y b (v 2)) 1=r x y*ev x y (T v):=by
  have U:=congrArg (ev x y) (euW (hv 1));have Vv:=congrArg (ev x y) (euW (hv 2))
  have Z:=congrArg (ev x y) (congrArg (dw 0) hz)
  simp [T,radial,Fin.sum_univ_three,pderiv_mul,pderiv_X,Pi.single_apply,ev,coords] at U Vv Z ⊢
  simp [raise,ew_formula,r,ev,coords]
  linear_combination (x 0*(1+x 0*y 0+x 1*y 1))*U+(x 1*(1+x 0*y 0+x 1*y 1))*Vv-(1+x 0*y 0+x 1*y 1)*Z
theorem exterior_chart (x y:A) (a b:ℕ) (v:V) (hv:∀i,v i∈biSpace 2 a b) (hz:radial v=0):
  ez x y (a+1) (v 2) 0-ez x y (a+1) (v 1) 1=ev x y (S v):=by
  have U:=congrArg (ev x y) (euZ (hv 1));have Vv:=congrArg (ev x y) (euZ (hv 2))
  have Z1:=congrArg (ev x y) (congrArg (dz 1) hz);have Z2:=congrArg (ev x y) (congrArg (dz 2) hz)
  simp [S,radial,Fin.sum_univ_three,pderiv_mul,pderiv_X,Pi.single_apply,ev,coords] at U Vv Z1 Z2 ⊢
  simp [ez_formula,r,ev,coords]
  linear_combination -(y 1)*U+(y 0)*Vv+(y 1)*Z1-(y 0)*Z2
theorem top_adjoint_chart (x y:A) (p q:ℕ) (f:P) (hf:f∈biSpace 2 p q):
 (-raise x y (ew x y q f) 1=r x y*ev x y (curl f 1)) ∧
 ( raise x y (ew x y q f) 0=r x y*ev x y (curl f 2)):=by
  have H:=congrArg (ev x y) (euW hf)
  simp [curl,Fin.sum_univ_three,ev,coords] at H ⊢
  simp [raise,ew_formula,r,ev,coords]
  constructor
  · linear_combination -(x 1*(1+x 0*y 0+x 1*y 1))*H
  · linear_combination (x 0*(1+x 0*y 0+x 1*y 1))*H

end AdS4CFT3.CP2ChargedChart
#print axioms AdS4CFT3.CP2ChargedChart.chern_deriv
#print axioms AdS4CFT3.CP2ChargedChart.exterior_chart


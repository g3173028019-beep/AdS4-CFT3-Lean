import AdS4CFT3.RenyiShapeTensorMetric
/-! # The intrinsic Einstein counterterm on the true rippled cutoff surface
A flat spectator coordinate embeds the three-dimensional Levi-Civita computation
in the already validated four-index machinery; all its mixed terms vanish.
Intrinsic curvature is not that of the undeformed cutoff hyperboloid. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.Cut
open Graviton Tensor Real Filter
open scoped Topology
def G(R F ρ:ℝ)(i:I):J:=if i=0 then radial 1 0 0 else if i=1 then radial F 0 0
  else hor (radial (2*R^2) 0 0) (spread (1/ρ^2) (-2/ρ^3) (6/ρ^4))
def h(R v c s:ℝ)(i:I):J:=times (orient i) (hor (radial (2*R^2*v) 0 0) (time c (-s) (-c)))
def α(i:I):ℝ:=if i=2 ∨ i=3 then 1 else 0
def Sc(g:I→J):ℝ:=∑i:I,inv g i*Ric g i i
def Ein(g:I→J)(i j:I):ℝ:=Ric g i j-(if i=j then (g i).x else 0)*Sc g/2
lemma n0{R F ρ:ℝ}(r:R≠0)(f:F≠0)(z:ρ≠0)(i:I):(G R F ρ i).x≠0:=by fin_cases i <;> norm_num [G,radial,hor,spread,r,f,z]
set_option maxHeartbeats 1600000 in
lemma Ric0{R F ρ:ℝ}(r:R≠0)(f:F≠0)(z:ρ≠0)(i j:I):
    Ric (G R F ρ) i j=if i=j then -α i*(G R F ρ i).x/R^2 else 0:=by
  fin_cases i <;> fin_cases j <;> norm_num [Ric,Fin.sum_univ_four,DΓ,Γ,lo,dlo,di,inv,G,α,hor,radial,spread] <;> field_simp [r,f,z] <;> ring
set_option maxHeartbeats 2000000 in
lemma dRic{R F ρ:ℝ}(r:R≠0)(f:F≠0)(z:ρ≠0)(v c s:ℝ)(i j:I):
    δRic (G R F ρ) (h R v c s) i j=comp i j*(2*R^2*v*c)*(-1/R^2+1/(2*F)):=by
  fin_cases i <;> fin_cases j <;> norm_num [δRic,Fin.sum_univ_four,δDΓ,δΓ,Γ,lo,dlo,dg0,dg1,di,inv,G,h,hor,times,radial,spread,time,comp,orient] <;>
    field_simp [r,f,z] <;> ring
lemma scal{R F ρ:ℝ}(r:R≠0)(f:F≠0)(z:ρ≠0):Sc (G R F ρ)= -2/R^2:=by
  unfold Sc;simp_rw [Ric0 r f z,ite_true];norm_num [Fin.sum_univ_four,inv,G,radial,hor,spread,α];field_simp [r,f,z] <;> ring
lemma scalD{R F ρ:ℝ}(r:R≠0)(f:F≠0)(z:ρ≠0)(v c s:ℝ):
    HasDerivAt (fun e=>Sc (affine (G R F ρ) (h R v c s) e)) 0 0:=by
  let g:=G R F ρ;let l:=h R v c s
  have d:HasDerivAt (fun e=>Sc (affine g l e))
      (∑i:I,(dg0 g l i*Ric g i i+inv g i*δRic g l i i)) 0:=by
    unfold Sc;apply HasDerivAt.fun_sum;intro i _;simpa only [at0] using (invD g l (n0 r f z i)).fun_mul (actual g l (n0 r f z) i i)
  apply d.congr_deriv;dsimp only [g,l]
  simp_rw [Ric0 r f z,ite_true,dRic r f z];norm_num [Fin.sum_univ_four,dg0,inv,G,h,hor,times,radial,spread,time,α,comp,orient] <;> ring
theorem counterterm{R F ρ:ℝ}(r:R≠0)(f:F≠0)(z:ρ≠0)(v c s:ℝ)(i j:I):
    HasDerivAt (fun e=>Ein (affine (G R F ρ) (h R v c s) e) i j) (comp i j*(2*R^2*v*c)/(2*F)) 0:=by
  let g:=G R F ρ;let l:=h R v c s
  have met:HasDerivAt (fun e=>if i=j then (affine g l e i).x else 0) (if i=j then (l i).x else 0) 0:=by
    split_ifs <;> first | apply lin | exact hasDerivAt_const 0 0
  apply ((actual g l (n0 r f z) i j).fun_sub ((met.fun_mul (scalD r f z v c s)).div_const 2)).congr_deriv
  simp only [g,l,at0,scal r f z,dRic r f z,mul_zero,add_zero]
  by_cases eq:i=j
  · subst j;simp [h,times,hor,time,radial,comp];ring
  · simp [comp,eq]
end AdS4CFT3.Renyi.Shape.Cut

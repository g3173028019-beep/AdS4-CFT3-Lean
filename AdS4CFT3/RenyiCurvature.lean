import AdS4CFT3.RenyiSaddle
import AdS4CFT3.GravitonCurvature
/-! # Coordinate Einstein–Maxwell equations of the charged replica saddle
Ordered coordinates are (radial, Euclidean time, horocyclic v, horocyclic u),
with H=e^(2u). The Ricci contractions and Christoffel quotient rule are reused
from the independent graviton dictionary rather than imposed as radial ODEs. -/
noncomputable section
namespace AdS4CFT3.Renyi
open Real Filter Set Graviton
open scoped Topology
def grid(R F P B H:ℝ)(i:I):Grid:=
  if i=0 then ⟨1/F,-P/F^2,0,2*P^2/F^3-B/F^2,0,0,0⟩
  else if i=1 then ⟨F,P,0,B,0,0,0⟩
  else if i=2 then ⟨R^2*H,2*R*H,2*R^2*H,2*H,4*R*H,4*R*H,4*R^2*H⟩
  else ⟨R^2,2*R,0,2,0,0,0⟩
def factor(R F P B:ℝ)(i:I):=if i=0 ∨ i=1 then -B/2-P/R else (-1-F-R*P)/R^2
set_option maxHeartbeats 1200000 in
theorem ricci_grid (R F P B H:ℝ)(hR:R≠0)(hF:F≠0)(hH:H≠0)(i j:I):
    ricci (grid R F P B H) i j=if i=j then (grid R F P B H i).v*factor R F P B i else 0:=by
  fin_cases i <;> fin_cases j <;> norm_num [ricci,Fin.sum_univ_four,dGamma,gamma,dnum,num,grid,Graviton.d,dd,factor] <;> field_simp [hR,hF,hH] <;> ring
def electric(Q R:ℝ)(i j:I):ℝ:=if i=0 ∧ j=1 then -Q/R^2 else if i=1 ∧ j=0 then Q/R^2 else 0
def stress (g:I→Grid)(Q R:ℝ)(i j:I):ℝ:=
  2*(∑l,electric Q R i l*electric Q R j l/(g l).v)-
    (if i=j then (g i).v else 0)*(2*Q^2/R^4)/2
theorem flux_square (R F P B H Q:ℝ)(hR:R≠0)(hF:F≠0)(hH:H≠0):
    (∑i:I,∑j:I,electric Q R i j^2/((grid R F P B H i).v*(grid R F P B H j).v))=2*Q^2/R^4:=by
  norm_num [Fin.sum_univ_four,electric,grid];field_simp [hR,hF,hH] <;> ring
theorem radial_angular (M Q:ℝ){R:ℝ}(hR:R≠0):
    -(fpp M Q R)/2-fp M Q R/R= -3+Q^2/R^4 ∧
      (-1-f M Q R-R*fp M Q R)/R^2= -3-Q^2/R^4:=by
  constructor <;> simp only [f,fp,fpp] <;> field_simp [hR] <;> ring
set_option maxHeartbeats 900000 in
theorem einstein_maxwell (M Q H:ℝ){R:ℝ}(hR:R≠0)(hF:f M Q R≠0)(hH:H≠0)(i j:I):
    let g:=grid R (f M Q R) (fp M Q R) (fpp M Q R) H
    ricci g i j= -3*(if i=j then (g i).v else 0)+stress g Q R i j:=by
  dsimp only;rw [ricci_grid _ _ _ _ _ hR hF hH];have h:=radial_angular M Q hR
  fin_cases i <;> fin_cases j <;> norm_num [factor,h.1,h.2,stress,grid,electric,Fin.sum_univ_four] <;> field_simp [hR,hF,hH] <;> ring
theorem scalar_trace (M Q H:ℝ){R:ℝ}(hR:R≠0)(hF:f M Q R≠0)(hH:H≠0):
    let g:=grid R (f M Q R) (fp M Q R) (fpp M Q R) H
    (∑i:I,ricci g i i/(g i).v)= -12:=by
  dsimp only;simp_rw [ricci_grid _ _ _ _ _ hR hF hH,if_true]
  have hy(i:I):(grid R (f M Q R) (fp M Q R) (fpp M Q R) H i).v≠0:=by fin_cases i <;> norm_num [grid,hR,hF,hH]
  simp_rw [mul_div_cancel_left₀ _ (hy _)]
  have h:=radial_angular M Q hR
  norm_num [Fin.sum_univ_four,factor,h.1,h.2];ring
end AdS4CFT3.Renyi

import AdS4CFT3.RenyiShapeBYCounterterm
import AdS4CFT3.RenyiBrownYork
/-! # First variation of the actual renormalized Brown–York shear at a finite cutoff
The outward normal is +√f ∂r. Both the induced and extrinsic curvature vary;
omitting the intrinsic counterterm would produce a linear divergence. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.Cut
open Tensor Real Graviton
def K(F:ℝ)(g:I→J)(i:I):=if i=0 then 0 else sqrt F*(g i).d 0/2
def tr(F:ℝ)(g:I→J):=∑i:I,inv g i*K F g i
def BYtensor(R F P B ρ v p b c s e:ℝ)(i:I):ℝ:=
  let g:=affine (geom R F P B ρ) (shear R v p b c s) e
  let cut:=affine (G R F ρ) (h R v c s) e
  R*(tr F g*(g i).x-K F g i-2*(g i).x+Ein cut i i)
lemma tr0 {R F ρ:ℝ}(r:R≠0)(f:F≠0)(z:ρ≠0)(P B:ℝ):
    tr F (geom R F P B ρ)=sqrt F*P/(2*F)+2*sqrt F/R:=by
  norm_num [tr,Fin.sum_univ_four,K,inv,geom,radial,hor,spread];field_simp [r,f,z];ring
lemma kD(F:ℝ)(g l:I→J)(i:I):
    HasDerivAt (fun e=>K F (affine g l e) i) (K F l i) 0:=by
  unfold K;by_cases z:i=0
  · simp only [z,ite_true];exact hasDerivAt_const 0 0
  · simp only [z,ite_false];exact ((lin ((g i).d 0) ((l i).d 0)).const_mul _).div_const 2
lemma trD {R F ρ:ℝ}(r:R≠0)(f:F≠0)(z:ρ≠0)(P B v p b c s:ℝ):
    HasDerivAt (fun e=>tr F (affine (geom R F P B ρ) (shear R v p b c s) e)) 0 0:=by
  let g:=geom R F P B ρ;let l:=shear R v p b c s
  have d:HasDerivAt (fun e=>tr F (affine g l e)) (∑i:I,(dg0 g l i*K F g i+inv g i*K F l i)) 0:=by
    unfold tr;apply HasDerivAt.fun_sum;intro i _;simpa only [at0] using (invD g l (nonzero r f z P B i)).fun_mul (kD F g l i)
  apply d.congr_deriv;norm_num [g,l,Fin.sum_univ_four,dg0,inv,K,geom,shear,hor,times,radial,time,spread];ring
def kcut(M Q R v p:ℝ):=2*v*BY.P M Q R-R^3*sqrt (f M Q R)*p+R^3*v/f M Q R
theorem measured_cutoff{M Q R ρ:ℝ}(r:0<R)(f0:0<f M Q R)(z:ρ≠0)(v p b c s:ℝ)(i:I)(a:i=2 ∨ i=3):
    HasDerivAt (fun e=>BYtensor R (f M Q R) (fp M Q R) (fpp M Q R) ρ v p b c s e i)
       (orient i*c*kcut M Q R v p) 0:=by
  let F:=f M Q R;let P:=fp M Q R;let B:=fpp M Q R
  let g:=geom R F P B ρ;let l:=shear R v p b c s
  have m:HasDerivAt (fun e=>(affine g l e i).x) ((l i).x) 0:=lin _ _
  have d:=((((trD r.ne' f0.ne' z P B v p b c s).fun_mul m).fun_sub (kD F g l i)).fun_sub (m.const_mul 2)).fun_add (counterterm r.ne' f0.ne' z v c s i i)
  apply (d.const_mul R).congr_deriv
  simp only [at0,tr0 r.ne' f0.ne' z]
  unfold kcut BY.P BY.Ktrace;rw [(BY.extrinsic r f0).1,(BY.extrinsic r f0).2]
  rcases a with rfl|rfl <;> norm_num [g,l,F,P,B,K,geom,shear,hor,times,radial,spread,time,comp,orient] <;>
    field_simp [r.ne',f0.ne',(sqrt_pos.mpr f0).ne'] <;> ring_nf <;> simp only [sq_sqrt f0.le] <;> ring
end AdS4CFT3.Renyi.Shape.Cut

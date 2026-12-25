import AdS4CFT3.RenyiShapeTensorWave
import AdS4CFT3.RenyiShapeTensorChart
/-! # The actual perturbed geometry has precisely the jets used in the curvature calculation
dρ²+dy²=2(du²+dw²) and dρ dy=du²−dw². Thus raising/lowering, cosτ's
second derivative and the hyperbolic conformal factor are all retained. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.Tensor
open Graviton Real
lemma translateD{y:ℝ→ℝ}{r v:ℝ}(h:HasDerivAt y v r):HasDerivAt (fun t=>y (r+t)) v 0:=by
  have e:HasDerivAt y v (r+0):=by simpa
  simpa only [Function.comp_def,mul_one] using e.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add r)
lemma Crad(f p b:ℝ→ℝ)(x:Point)(d:HasDerivAt f (p x.r) x.r)(d':HasDerivAt p (b x.r) x.r):
    Coords (fun s=>radial (f s.r) (p s.r) (b s.r)) x:=by
  constructor
  · intro i;fin_cases i <;> norm_num [step,radial] <;> first | exact translateD d | exact hasDerivAt_const _ _
  · intro i j;fin_cases i <;> fin_cases j <;> norm_num [step,radial] <;> first | exact translateD d' | exact hasDerivAt_const _ _
lemma Ctime(f p b:ℝ→ℝ)(x:Point)(d:HasDerivAt f (p x.τ) x.τ)(d':HasDerivAt p (b x.τ) x.τ):
    Coords (fun s=>time (f s.τ) (p s.τ) (b s.τ)) x:=by
  constructor
  · intro i;fin_cases i <;> norm_num [step,time] <;> first | exact translateD d | exact hasDerivAt_const _ _
  · intro i j;fin_cases i <;> fin_cases j <;> norm_num [step,time] <;> first | exact translateD d' | exact hasDerivAt_const _ _
lemma Cspace(f p b:ℝ→ℝ)(x:Point)(d:HasDerivAt f (p x.ρ) x.ρ)(d':HasDerivAt p (b x.ρ) x.ρ):
    Coords (fun s=>spread (f s.ρ) (p s.ρ) (b s.ρ)) x:=by
  constructor
  · intro i;fin_cases i <;> norm_num [step,spread] <;> first | exact translateD d | exact hasDerivAt_const _ _
  · intro i j;fin_cases i <;> fin_cases j <;> norm_num [step,spread] <;> first | exact translateD d' | exact hasDerivAt_const _ _
lemma Chorm{A B:Point→J}{x:Point}(a:Coords A x)(b:Coords B x):Coords (fun s=>hor (A s) (B s)) x:=by
  constructor
  · intro i;simpa only [hor,atOrigin] using (a.first i).fun_mul (b.first i)
  · intro i j
    apply (((a.second i j).fun_mul (b.first i)).fun_add ((a.first i).fun_mul (b.second i j))).congr_deriv
    simp only [hor,atOrigin];ring
lemma Cscale{A:Point→J}{x:Point}(a:Coords A x)(s:ℝ):Coords (fun t=>times s (A t)) x:=by
  exact ⟨fun i=>(a.first i).const_mul s,fun i j=>(a.second i j).const_mul s⟩
def bg(M Q:ℝ)(i:I)(x:Point):=geom x.r (f M Q x.r) (fp M Q x.r) (fpp M Q x.r) x.ρ i
def pert(y p b:ℝ→ℝ)(i:I)(x:Point):=shear x.r (y x.r) (p x.r) (b x.r) (cos x.τ) (sin x.τ) i
lemma quadratic(r:ℝ):HasDerivAt (fun t:ℝ=>2*t^2) (4*r) r:=by
  apply (((hasDerivAt_id' r).fun_pow 2).const_mul 2).congr_deriv;ring
lemma q2(r:ℝ):HasDerivAt (fun t:ℝ=>4*t) 4 r:=by simpa using (hasDerivAt_id' r).const_mul 4
lemma bg_coords{M Q:ℝ}{x:Point}(r:x.r≠0)(z:x.ρ≠0)(p:f M Q x.r≠0)(i:I):Coords (bg M Q i) x:=by
  have df:=f_deriv M Q r;have ddf:=fp_deriv M Q r
  change Coords (fun s=>geom s.r (f M Q s.r) (fp M Q s.r) (fpp M Q s.r) s.ρ i) x
  by_cases hi:i=0
  · simp only [geom,hi,if_true]
    apply Crad (fun t=>1/f M Q t) (fun t=> -fp M Q t/(f M Q t)^2) (fun t=>2*(fp M Q t)^2/(f M Q t)^3-fpp M Q t/(f M Q t)^2) x
    · simpa using (hasDerivAt_const x.r (1:ℝ)).fun_div df p
    · apply (ddf.neg.fun_div (df.fun_pow 2) (pow_ne_zero 2 p)).congr_deriv
      simp only [Pi.neg_apply];field_simp [p] <;> ring
  · by_cases h1:i=1
    · simp only [geom,hi,h1,if_false,if_true];exact Crad (f M Q) (fp M Q) (fpp M Q) x df ddf
    · simp only [geom,hi,h1,if_false]
      apply Chorm (Crad (fun t=>2*t^2) (fun t=>4*t) (fun _=>4) x (quadratic x.r) (q2 x.r));apply Cspace (fun t=>1/t^2) (fun t=> -2/t^3) (fun t=>6/t^4) x
      · apply ((hasDerivAt_const x.ρ (1:ℝ)).fun_div ((hasDerivAt_id' x.ρ).fun_pow 2) (pow_ne_zero 2 z)).congr_deriv
        field_simp [z] <;> ring
      · apply ((hasDerivAt_const x.ρ (-2:ℝ)).fun_div ((hasDerivAt_id' x.ρ).fun_pow 3) (pow_ne_zero 3 z)).congr_deriv
        field_simp [z] <;> ring
lemma pert_coords{y p b:ℝ→ℝ}{x:Point}(d:HasDerivAt y (p x.r) x.r)(dd:HasDerivAt p (b x.r) x.r)(i:I):
    Coords (pert y p b i) x:=by
  apply Cscale;apply Chorm
  · apply Crad (fun t=>2*t^2*y t) (fun t=>4*t*y t+2*t^2*p t) (fun t=>4*y t+8*t*p t+2*t^2*b t) x
    · exact (quadratic x.r).fun_mul d
    · apply (((q2 x.r).fun_mul d).fun_add ((quadratic x.r).fun_mul dd)).congr_deriv;ring
  · apply Ctime cos (fun t=> -sin t) (fun t=> -cos t) x
    · exact Real.hasDerivAt_cos _
    · simpa only [Pi.neg_def] using (Real.hasDerivAt_sin x.τ).neg
theorem field_equation{M Q:ℝ}{x:Point}(r:x.r≠0)(z:x.ρ≠0)(f0:f M Q x.r≠0)
    {y p b:ℝ→ℝ}(d:HasDerivAt y (p x.r) x.r)(dd:HasDerivAt p (b x.r) x.r)(i j:I):
    HasDerivAt (fun e=>coordinateRic (deform (bg M Q) (pert y p b) e) x i j-
      matter M Q x.r (rows (deform (bg M Q) (pert y p b) e) x) i j)
      (-(comp i j*cos x.τ*response x.r (f M Q x.r) (fp M Q x.r) (y x.r) (p x.r) (b x.r))) 0:=by
  have h:=exact_variation (bg_coords r z f0) (pert_coords d dd) (nonzero r f0 z _ _) i j
  apply (h.fun_sub (matterD r f0 z M Q _ _ _ _ _ _ _ i j)).congr_deriv
  change δRic (geom _ _ _ _ _) (shear _ _ _ _ _ _) i j-_=_
  rw [curvature r f0 z];unfold δsource;rw [(radial_angular M Q r).2];ring
end AdS4CFT3.Renyi.Shape.Tensor

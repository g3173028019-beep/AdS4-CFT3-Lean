import AdS4CFT3.D4FluxM2TorusSquareCharts
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! # Algebraically solvable giant-torus profile at half a Hopf winding

This occurs for integer data k=2s. Its special shape exponent makes the
latitude sine exactly 2cosh(log r)/exp C. The equatorial log radii are
opposites, and setting sinh(log r)=b sin t cancels the square-root fold
without any limiting approximation. -/
noncomputable section
namespace AdS4CFT3.D4FluxHalfWindingMeridian
open Real Set
open D4FluxM2TorusFirstIntegral hiding slope
open D4FluxM2TorusMeridian (amplitude_eq)
open D4FluxM2TorusSmoothSheets (height)
open D4FluxM2TorusTopology (Window)
def w:ℝ:=1/2
def width (C:ℝ):ℝ:=sqrt ((exp C/2)^2-1)
def xcoord (C t:ℝ):ℝ:=arsinh (width C*sin t)
def scale (C t:ℝ):ℝ:=sqrt (1+(width C*sin t)^2)
def dx (C t:ℝ):ℝ:=width C*cos t/scale C t
theorem wpos:0<w:=by norm_num [w]
theorem origin:pivot w=0:=by norm_num [pivot,w]
theorem profile (C x:ℝ):amplitude w C x=2*cosh x/exp C := by
  have R:0<exp x:=exp_pos _
  have A:a w=1:=by norm_num [a,w]
  rw [amplitude,shape,A,one_mul,exp_sub,exp_sub,exp_log (by positivity),radial_square,cosh_eq,exp_neg]
  field_simp [R.ne',(exp_pos C).ne'];ring
theorem critical_level:shape w (pivot w)=log 2:=by rw [origin];norm_num [shape,a,w]
theorem super {C:ℝ} (W:Window w C):2<exp C := by
  have z:shape w (pivot w)<C:=(W.inside _).mpr (D4FluxM2TorusFoldIntegrability.pivot_inside wpos W)
  rw [critical_level] at z
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mp z
theorem width_sq {C:ℝ} (c:2<exp C):width C^2=(exp C/2)^2-1 := by
  apply Real.sq_sqrt;nlinarith [mul_pos (show 0<exp C/2-1 by linarith) (show 0<exp C/2+1 by linarith)]
theorem width_pos {C:ℝ} (c:2<exp C):0<width C := by
  apply Real.sqrt_pos.mpr;nlinarith [mul_pos (show 0<exp C/2-1 by linarith) (show 0<exp C/2+1 by linarith)]
theorem scale_pos (C t:ℝ):0<scale C t:=sqrt_pos.mpr (by nlinarith [sq_nonneg (width C*sin t)])
theorem scale_sq (C t:ℝ):scale C t^2=1+(width C*sin t)^2:=
  Real.sq_sqrt (by nlinarith [sq_nonneg (width C*sin t)])
theorem outer {C:ℝ} (c:2<exp C):2*cosh (arsinh (width C))=exp C:=by
  rw [cosh_arsinh,width_sq c,show 1+((exp C/2)^2-1)=(exp C/2)^2 by ring,sqrt_sq (by positivity)];ring
theorem endpoints {C:ℝ} (W:Window w C):
    W.lo= -arsinh (width C) ∧ W.hi=arsinh (width C) := by
  have c:=super W;have p:=D4FluxM2TorusFoldIntegrability.pivot_inside wpos W;rw [origin] at p
  have pos:0<arsinh (width C):=Real.arsinh_pos_iff.mpr (width_pos c)
  have e:shape w (arsinh (width C))=C:=(amplitude_eq ..).mp (by rw [profile,outer c,div_self (exp_pos _).ne'])
  have f:shape w (-arsinh (width C))=C:=(amplitude_eq ..).mp (by rw [profile,cosh_neg,outer c,div_self (exp_pos _).ne'])
  exact ⟨((W.roots _).mp f|>.resolve_right (by linarith [p.2])).symm,
    ((W.roots _).mp e|>.resolve_left (by linarith [p.1])).symm⟩
theorem cast_jet (C t:ℝ):HasDerivAt (xcoord C) (dx C t) t := by
  have a:=(Real.hasDerivAt_arsinh _).comp t ((Real.hasDerivAt_sin t).const_mul (width C))
  convert a using 1 <;> first | rfl | (unfold dx scale;ring)
theorem positive_dx {C t:ℝ} (c:2<exp C) (ht:t∈Ioo 0 (π/2)):0<dx C t :=
  div_pos (mul_pos (width_pos c) (cos_pos_of_mem_Ioo ⟨by linarith [ht.1,pi_pos],ht.2⟩)) (scale_pos ..)
theorem chart_ends (C:ℝ):xcoord C 0=0 ∧ xcoord C (π/2)=arsinh (width C):=by simp [xcoord]
theorem chart_inside {C t:ℝ} (W:Window w C) (ht:t∈Ioo 0 (π/2)) :
    0<xcoord C t ∧ xcoord C t<W.hi := by
  have a:0<sin t:=sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2,pi_pos])
  have b:sin t<1:=by
    have v:=strictMonoOn_sin (show t∈Icc (-(π/2)) (π/2) from ⟨by linarith [ht.1,pi_pos],ht.2.le⟩)
      (right_mem_Icc.mpr (by linarith [pi_pos])) ht.2
    simpa only [sin_pi_div_two] using v
  have p:=width_pos (super W)
  exact ⟨Real.arsinh_pos_iff.mpr (mul_pos p a),(endpoints W).2 ▸ (Real.arsinh_lt_arsinh.mpr (mul_lt_of_lt_one_right p b))⟩
theorem amplitude_chart (C t:ℝ):amplitude w C (xcoord C t)=2*scale C t/exp C:=by rw [profile,xcoord,cosh_arsinh];rfl
theorem height_chart {C t:ℝ} (W:Window w C) (ht:t∈Ioo 0 (π/2)):
    height w C (xcoord C t)=2*width C*cos t/exp C := by
  have p:=width_pos (super W)
  have co:=cos_pos_of_mem_Ioo (show t∈Ioo (-(π/2)) (π/2) from ⟨by linarith [ht.1,pi_pos],ht.2⟩)
  rw [height,amplitude_chart]
  apply Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity) |>.mpr
  have e:=width_sq (super W);have g:=scale_sq C t
  field_simp [(exp_pos C).ne'];linear_combination 4*g+4*(width C)^2*(Real.sin_sq_add_cos_sq t)+4*e
end AdS4CFT3.D4FluxHalfWindingMeridian
#print axioms AdS4CFT3.D4FluxHalfWindingMeridian.height_chart

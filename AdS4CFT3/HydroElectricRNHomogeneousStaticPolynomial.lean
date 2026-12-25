import Mathlib
/-!
# Exact homogeneous static charged solution

The homogeneous RN radial equations have an explicit static
polynomial family at every a≥0, including the double-zero
extremal value a=3. The independent momentum constant is
not the same as the selected s→0 optical solution. Both the
metric normal coefficient and the current follow in closed form.
-/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousStatic

def lapse (a u:ℝ):ℝ:=1-(1+a)*u^3+a*u^4
def lapseD (a u:ℝ):ℝ:=-3*(1+a)*u^2+4*a*u^3
def gamma (a:ℝ):ℝ:=4*a/(3*(1+a))
def optical (a:ℝ) (R:ℂ) (u:ℝ):ℂ:=R*(1-(gamma a:ℂ)*(u:ℂ))
def opticalD (a:ℝ) (R:ℂ):ℂ:=-(gamma a:ℂ)*R
def gauge (a:ℝ) (L C:ℂ) (u:ℝ):ℂ:=optical a (L+C) u-C
def metric (a:ℝ) (B L C:ℂ) (u:ℝ):ℂ:=
  B+4*(L+C)*((u:ℂ)^3/3-(gamma a:ℂ)*(u:ℂ)^4/4)
def metricD (a:ℝ) (L C:ℂ) (u:ℝ):ℂ:=4*(u:ℂ)^2*optical a (L+C) u
def metricDD (a:ℝ) (L C:ℂ) (u:ℝ):ℂ:=
  8*(u:ℂ)*optical a (L+C) u+4*(u:ℂ)^2*opticalD a (L+C)
def current (a:ℝ) (B L C:ℂ) (u:ℝ):ℂ:=
  -(a:ℂ)*metric a B L C u+(lapse a u:ℂ)*opticalD a (L+C)

lemma gamma_scale {a:ℝ} (ha:0≤a):3*(1+a)*gamma a=4*a:=by
  unfold gamma
  field_simp [show (1+a:ℝ)≠0 by positivity]
lemma gamma_scale_complex {a:ℝ} (ha:0≤a):
    3*(1+(a:ℂ))*(gamma a:ℂ)=4*(a:ℂ):=by
  exact_mod_cast gamma_scale ha

lemma optical_deriv (a:ℝ) (R:ℂ) (u:ℝ):HasDerivAt (optical a R) (opticalD a R) u:=by
  have X:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  apply (((X.const_mul (gamma a:ℂ)).const_sub 1).const_mul R).congr_deriv
  unfold opticalD
  ring
lemma gauge_deriv (a:ℝ) (L C:ℂ) (u:ℝ):
    HasDerivAt (gauge a L C) (opticalD a (L+C)) u:=
  (optical_deriv a (L+C) u).sub_const C
lemma metric_deriv (a:ℝ) (B L C:ℂ) (u:ℝ):
    HasDerivAt (metric a B L C) (metricD a L C u) u:=by
  have X:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  apply (((((X.fun_pow 3).div_const 3).fun_sub (((X.fun_pow 4).const_mul (gamma a:ℂ)).div_const 4)).const_mul
    (4*(L+C))).const_add B).congr_deriv
  unfold metricD optical
  ring
lemma metric_second (a:ℝ) (L C:ℂ) (u:ℝ):
    HasDerivAt (metricD a L C) (metricDD a L C u) u:=by
  have X:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  apply (((X.fun_pow 2).const_mul 4).fun_mul (optical_deriv a (L+C) u)).congr_deriv
  unfold metricDD
  ring

theorem actual_static_optical {a:ℝ} (ha:0≤a) (R:ℂ) (u:ℝ):
    (lapseD a u:ℂ)*opticalD a R-4*(a:ℂ)*(u:ℂ)^2*optical a R u=0:=by
  unfold lapseD opticalD optical
  push_cast
  linear_combination (norm:=ring) (u:ℂ)^2*R*gamma_scale_complex ha

theorem static_momentum (a:ℝ) (L C:ℂ) (u:ℝ):
    metricD a L C u=4*(u:ℂ)^2*(gauge a L C u+C):=by
  unfold metricD gauge;ring

theorem radial_einstein (a:ℝ) (L C:ℂ) {u:ℝ} (u0:u≠0):
    metricD a L C u/(u:ℂ)-metricDD a L C u/2+2*(u:ℂ)^2*opticalD a (L+C)=0:=by
  unfold metricD metricDD
  field_simp [ofReal_ne_zero.mpr u0]
  ring

theorem static_maxwell {a:ℝ} (ha:0≤a) (L C:ℂ) (u:ℝ):
    (lapseD a u:ℂ)*opticalD a (L+C)-(a:ℂ)*metricD a L C u=0:=by
  unfold metricD
  linear_combination (norm:=ring) actual_static_optical ha (L+C) u

theorem exact_static_current {a:ℝ} (ha:0≤a) (B L C:ℂ) (u:ℝ):
    current a B L C u=-(a:ℂ)*B-(gamma a:ℂ)*(L+C):=by
  unfold current metric lapse opticalD
  push_cast
  linear_combination (norm:=ring) (u:ℂ)^3*(L+C)/3*gamma_scale_complex ha

theorem boundary_sources (a:ℝ) (B L C:ℂ):
    gauge a L C 0=L∧metric a B L C 0=B:=by
  simp [gauge,optical,metric]

theorem exact_horizon {a:ℝ} (ha:0≤a) (B L C:ℂ):
    gauge a L C 1=(L+C)*((3-a:ℝ)/(3*(1+a)))-C ∧
    current a B L C 1=-(a:ℂ)*B-(gamma a:ℂ)*(L+C):=by
  refine ⟨?_,exact_static_current ha B L C 1⟩
  have h:1-gamma a=(3-a)/(3*(1+a)):=by
    unfold gamma;field_simp [show 1+a≠0 by positivity];ring
  unfold gauge optical
  rw [Complex.ofReal_one,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,h]
  push_cast
  norm_num

theorem extremal_horizon (B L C:ℂ):
    gauge 3 L C 1= -C ∧
    metric 3 B L C 1=B+(L+C)/3 ∧
    current 3 B L C 1= -3*B-L-C:=by
  refine ⟨?_,?_,?_⟩ <;> norm_num [gauge,optical,metric,gamma,current,opticalD,lapse] <;> ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousStatic

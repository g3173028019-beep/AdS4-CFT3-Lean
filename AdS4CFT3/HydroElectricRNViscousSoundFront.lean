import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# A finite-thickness compressive sound front in the dissipative CFT closure

The model is the weak sound amplitude equation in the rest frame of a
planar 2+1-dimensional conformal fluid. The coefficient of rapidity in
the speed is 1/2. This calculation is exact for that first-order closure;
it does not replace the full nonlinear Einstein–Maxwell boundary problem.
-/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous

def occupation (z : ℝ) := (1+Real.exp z)⁻¹

theorem occupation_range (z : ℝ) : 0<occupation z ∧ occupation z<1 := by
  constructor
  · unfold occupation; positivity
  · unfold occupation; exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (Real.exp_pos _))

theorem occupation_deriv (z : ℝ) : HasDerivAt occupation (-(occupation z*(1-occupation z))) z := by
  have n:1+Real.exp z≠0 := by positivity
  apply (((Real.hasDerivAt_exp z).const_add 1).inv n).congr_deriv
  unfold occupation; field_simp [n]; ring

theorem occupation_reflect (z : ℝ) : occupation (-z)=1-occupation z := by
  unfold occupation; rw [Real.exp_neg]
  have p:0<Real.exp z := Real.exp_pos _
  field_simp [p.ne',show 1+Real.exp z≠0 by positivity,show 1+(Real.exp z)⁻¹≠0 by positivity]; ring

theorem occupation_limits : Tendsto occupation atTop (𝓝 0) ∧ Tendsto occupation atBot (𝓝 1) := by
  have p:Tendsto (fun x:ℝ=>1+Real.exp x) atTop atTop := tendsto_atTop_mono (fun x=>by linarith) Real.tendsto_exp_atTop
  have P:Tendsto occupation atTop (𝓝 0) := tendsto_inv_atTop_zero.comp p
  have b:=(P.comp tendsto_neg_atBot_atTop).const_sub 1
  refine ⟨P,?_⟩; rw [sub_zero] at b; apply b.congr
  intro z; change 1-occupation (-z)=_; rw [occupation_reflect]; ring

def waveRate (d Γ : ℝ) := d/(4*Γ)

def frontWidth (d Γ : ℝ) := 8*Γ/d

def speed (c right d : ℝ) := c+right/2+d/4

def direction (d Γ x : ℝ) := occupation (waveRate d Γ*x)

def profile (right d Γ x : ℝ) := right+d*direction d Γ x

def gradient (d Γ x : ℝ) := -d*waveRate d Γ*direction d Γ x*(1-direction d Γ x)

def curvature (d Γ x : ℝ) :=
  d*(waveRate d Γ)^2*direction d Γ x*(1-direction d Γ x)*(1-2*direction d Γ x)

theorem shape_deriv (d Γ x : ℝ) : HasDerivAt (direction d Γ)
    (-(waveRate d Γ)*direction d Γ x*(1-direction d Γ x)) x := by
  apply ((occupation_deriv _).comp x ((hasDerivAt_id' x).const_mul (waveRate d Γ))).congr_deriv
  unfold direction; ring

theorem profile_deriv (right d Γ x : ℝ) : HasDerivAt (profile right d Γ) (gradient d Γ x) x := by
  apply (((shape_deriv d Γ x).const_mul d).const_add right).congr_deriv; unfold gradient; ring

theorem gradient_deriv (d Γ x : ℝ) : HasDerivAt (gradient d Γ) (curvature d Γ x) x := by
  let h:=shape_deriv d Γ x
  apply (((h.const_mul (-d*waveRate d Γ)).fun_mul (h.const_sub 1))).congr_deriv
  unfold curvature; ring

/-- The exact differentiated traveling-wave identity. -/
theorem stationary_burgers {Γ : ℝ} (g : Γ≠0) (c right d x : ℝ) :
    (c+profile right d Γ x/2-speed c right d)*gradient d Γ x=Γ*curvature d Γ x := by
  unfold profile speed gradient curvature waveRate; field_simp [g]; ring

def moving (c right d Γ t x : ℝ) := profile right d Γ (x-speed c right d*t)

theorem moving_time (c right d Γ t x : ℝ) : HasDerivAt (fun τ=>moving c right d Γ τ x)
    (-speed c right d*gradient d Γ (x-speed c right d*t)) t := by
  apply ((profile_deriv right d Γ _).comp t (((hasDerivAt_id' t).const_mul (speed c right d)).const_sub x)).congr_deriv; ring

theorem moving_space (c right d Γ t x : ℝ) : HasDerivAt (moving c right d Γ t)
    (gradient d Γ (x-speed c right d*t)) x := by
  apply ((profile_deriv right d Γ _).comp x ((hasDerivAt_id' x).sub_const (speed c right d*t))).congr_deriv; ring

theorem moving_space2 (c right d Γ t x : ℝ) : HasDerivAt (fun z=>deriv (moving c right d Γ t) z)
    (curvature d Γ (x-speed c right d*t)) x := by
  simp_rw [(moving_space c right d Γ t _).deriv]
  apply ((gradient_deriv d Γ _).comp x ((hasDerivAt_id' x).sub_const (speed c right d*t))).congr_deriv; ring

theorem nonlinear_sound_equation {Γ : ℝ} (g : Γ≠0) (c right d t x : ℝ) :
    deriv (fun τ=>moving c right d Γ τ x) t+(c+moving c right d Γ t x/2)*deriv (moving c right d Γ t) x=
      Γ*deriv (fun z=>deriv (moving c right d Γ t) z) x := by
  rw [(moving_time ..).deriv,(moving_space ..).deriv,(moving_space2 ..).deriv]
  unfold moving; rw [←stationary_burgers g c right d _]; ring

/-- End states and monotone compression, valid at every finite rate. -/
theorem front_properties {d Γ : ℝ} (dp : 0<d) (gp : 0<Γ) (right : ℝ) :
    Tendsto (profile right d Γ) atBot (𝓝 (right+d)) ∧ Tendsto (profile right d Γ) atTop (𝓝 right) ∧
      (∀x:ℝ,gradient d Γ x<0) ∧ waveRate d Γ*frontWidth d Γ=2 := by
  have k:0<waveRate d Γ := by unfold waveRate; positivity
  have l:=occupation_limits.2.comp (tendsto_id.const_mul_atBot k)
  have r:=occupation_limits.1.comp (tendsto_id.const_mul_atTop k)
  constructor
  · change Tendsto (fun x:ℝ=>right+d*occupation (waveRate d Γ*x)) _ _
    simpa only [Function.comp_def,id_eq,mul_one] using (l.const_mul d).const_add right
  constructor
  · change Tendsto (fun x:ℝ=>right+d*occupation (waveRate d Γ*x)) _ _
    simpa only [Function.comp_def,id_eq,mul_zero,add_zero] using (r.const_mul d).const_add right
  constructor
  · intro x; have h:=occupation_range (waveRate d Γ*x); unfold gradient direction
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos dp) k) h.1) (sub_pos.mpr h.2)
  · unfold waveRate frontWidth; field_simp [dp.ne',gp.ne']; norm_num

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous

import AdS4CFT3.DiskQESCovariantConeTraceDictionary
import AdS4CFT3.DiskQESCovariantNullNesting

/-!
# The finite-cut kernel versus the ordinary circular Poisson measure

The squared-pole bulk kernel equals the simple-pole Poisson measure
plus the angular derivative of an explicitly periodic drift.
This yields its enhancement of the normalizable Fourier response,
with the true normalized angular measure rather than an assumed ODE
boundary coefficient or a Fourier truncation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeKernel.Spectrum

def simple (t θ : ℝ) := t/denom t θ
def drift (t θ : ℝ) := lat t*t*sin θ/denom t θ
def probe (n : ℕ) (θ : ℝ) := cos ((n:ℝ)*θ)
def moment (F : ℝ→ℝ) (n : ℕ) := meanRim (fun θ=>F θ*probe n θ)
def attenuation (t : ℝ) := lat t/(1+t)

theorem mean_linear {f g : ℝ→ℝ} (F : Continuous f) (G : Continuous g) (u v : ℝ) :
    meanRim (fun y=>u*f y+v*g y)=u*meanRim f+v*meanRim g := by
  unfold meanRim
  rw [intervalIntegral.integral_add ((F.const_mul u).intervalIntegrable ..) ((G.const_mul v).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]; ring

theorem mean_scale (f : ℝ→ℝ) (u : ℝ) : meanRim (fun y=>u*f y)=u*meanRim f := by
  unfold meanRim; rw [intervalIntegral.integral_const_mul,mul_div_assoc]

theorem mean_const (x : ℝ) : meanRim (fun _=>x)=x := by
  unfold meanRim; rw [intervalIntegral.integral_const]; simp only [smul_eq_mul,sub_neg_eq_add,←two_mul]
  field_simp [pi_pos.ne']

theorem probe_cont (n:ℕ) : Continuous (probe n) := by unfold probe; fun_prop

theorem simple_cont {t : ℝ} (T : t∈Ioo (0:ℝ) 1) : Continuous (simple t) := by
  apply continuous_const.div (continuous_const.sub (continuous_const.mul continuous_cos))
  exact fun θ=>(denom_pos T θ).ne'

theorem bulk_cont {t : ℝ} (T : t∈Ioo (0:ℝ) 1) : Continuous (bulk t) := by
  apply continuous_const.div ((continuous_const.sub (continuous_const.mul continuous_cos)).pow 2)
  exact fun θ=>pow_ne_zero 2 (denom_pos T θ).ne'

theorem bulk_mass {t : ℝ} (T : t∈Ioo (0:ℝ) 1) : meanRim (bulk t)=1 := by
  obtain ⟨Q,E⟩:=covers_depth (show t∈Ioc (0:ℝ) 1 from ⟨T.1,T.2.le⟩)
  have V:=(probability Q).1
  simp_rw [metric_kernel Q,E] at V
  unfold meanRim; rw [V,div_self (by positivity : 2*π≠0)]

theorem drift_jet {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (θ : ℝ) :
    HasDerivAt (drift t) (bulk t θ-simple t θ) θ := by
  apply (((hasDerivAt_sin θ).const_mul (lat t*t)).fun_div (denom_angular t θ) (denom_pos T θ).ne').congr_deriv
  unfold bulk simple; field_simp [(denom_pos T θ).ne']
  have tr : t^2=1-lat t^2 := by linarith only [(lat_data T).2.2]
  have sc:=sin_sq_add_cos_sq θ
  rw [tr]; unfold denom
  linear_combination (norm:=ring_nf) -t*lat t^2*sc

theorem simple_probability {t : ℝ} (T : t∈Ioo (0:ℝ) 1) : meanRim (simple t)=1 := by
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:= -π) (b:=π)
    (fun θ _=>drift_jet T θ) (((bulk_cont T).sub (simple_cont T)).intervalIntegrable (μ:=volume) ..)
  change (∫θ in -π..π,bulk t θ-simple t θ)=drift t π-drift t (-π) at I
  rw [intervalIntegral.integral_sub ((bulk_cont T).intervalIntegrable ..) ((simple_cont T).intervalIntegrable ..)] at I
  simp only [drift,sin_neg,sin_pi,neg_zero,mul_zero,zero_div,sub_zero] at I
  have H:=bulk_mass T
  unfold meanRim at H ⊢; rwa [←sub_eq_zero.mp I]

theorem harmonic_mean {n : ℕ} (N : 0<n) : meanRim (probe n)=0 := by
  have n0 : (n:ℝ)≠0 := by exact_mod_cast N.ne'
  have F (θ:ℝ) : HasDerivAt (fun x=>sin ((n:ℝ)*x)/(n:ℝ)) (probe n θ) θ := by
    apply (((hasDerivAt_id' θ).const_mul (n:ℝ)).sin.div_const _).congr_deriv
    unfold probe; field_simp [n0]
  unfold meanRim
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>F θ) ((probe_cont n).intervalIntegrable (μ:=volume) ..),
    mul_neg,sin_neg,sin_nat_mul_pi]; simp

theorem neighbors (n : ℕ) (θ : ℝ) :
    probe (n+2) θ+probe n θ=2*cos θ*probe (n+1) θ ∧
    probe n θ-probe (n+2) θ=2*sin θ*sin (((n:ℝ)+1)*θ) := by
  have l : (n:ℝ)*θ=(((n:ℝ)+1)*θ)-θ := by ring
  have r : ((n:ℝ)+2)*θ=(((n:ℝ)+1)*θ)+θ := by ring
  unfold probe; push_cast; rw [r,l,cos_add,cos_sub]; constructor <;> ring

#print axioms drift_jet
#print axioms simple_probability
end AdS4CFT3.DiskQES.ConeKernel.Spectrum

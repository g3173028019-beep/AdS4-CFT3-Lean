import AdS4CFT3.DiskQESAngularIntegrableDegenerateFlux
import AdS4CFT3.DiskQESAngularPositiveModeAxisEnergyFlux
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Actual zero-mode shifted current rigidity from finite physical energy
In the zero output channel the strong shifted Jacobi equation
is exactly J′=(p u′−A)′=0. Thus the real current J is
constant throughout (0,1). The actual weighted slope and
source normalized moment are L², so J/√p is L². At the
physical axis p(1−s)=O(s); the square of this dual current
is integrable, yet its product with p is the constant J².
The verified linearly-degenerate L¹ endpoint lemma rules
out any nonzero constant. Hence p u′=A pointwise, without
imposing an artificial zero-mode Dirichlet condition
at the disk axis.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_zero_mode_shifted_flux_rigid {u A : ℝ→ℝ} (U : radialC2 u)
    (D : ∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>radialWeight x*deriv u x-A x) 0 t)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv u t)^2) (Ioo (0:ℝ) 1) volume)
    (S : MemLp (fun t=>A t/sqrt (radialWeight t)) 2 (volume.restrict (Ioo (0:ℝ) 1))):
    ∀t∈Ioo (0:ℝ) 1,radialWeight t*deriv u t=A t := by
  let J:=fun t=>radialWeight t*deriv u t-A t
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  have DJ:DifferentiableOn ℝ J (Ioo (0:ℝ) 1):=fun t T=>(D t T).differentiableAt.differentiableWithinAt
  have EJ:EqOn (deriv J) 0 (Ioo (0:ℝ) 1):=fun t T=>(D t T).deriv
  obtain ⟨c,E⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo (0:ℝ) 1).isPreconnected DJ EJ
  have RC:ContinuousOn (fun t=>sqrt (radialWeight t)*deriv u t) (Ioo (0:ℝ) 1):=by
    intro t T
    exact (((jacobi_radial_weight_d T).continuousAt.sqrt).mul
      (U t T).2.continuousAt).continuousWithinAt
  have RI:Integrable (fun t=>(sqrt (radialWeight t)*deriv u t)^2) μ:=by
    apply R.congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    have P:0≤radialWeight t:=(div_pos (ang_pos T) (sq_pos_of_pos T.1)).le
    change radialWeight t*(deriv u t)^2=(sqrt (radialWeight t)*deriv u t)^2
    rw [mul_pow,sq_sqrt P]
  have RL:MemLp (fun t=>sqrt (radialWeight t)*deriv u t) 2 μ:=
    (memLp_two_iff_integrable_sq (RC.aestronglyMeasurable measurableSet_Ioo)).mpr RI
  have L0:MemLp (fun t=>J t/sqrt (radialWeight t)) 2 μ:=by
    apply MemLp.ae_eq ?_ (RL.sub S)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
    change sqrt (radialWeight t)*deriv u t-A t/sqrt (radialWeight t)=J t/sqrt (radialWeight t)
    unfold J
    field_simp [(sqrt_pos.mpr P).ne']
    rw [sq_sqrt P.le]
    ring
  let F:=fun t=>(J t/sqrt (radialWeight t))^2
  have FI:IntegrableOn F (Ioo (0:ℝ) 1) volume:=L0.integrable_sq
  have I0:IntervalIntegrable F volume 0 1:=(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr FI
  have I1:IntervalIntegrable (fun s=>F (1-s)) volume 0 1:=by
    simpa only [sub_self,sub_zero] using (I0.comp_sub_left 1).symm
  have I2:IntegrableOn (fun s=>F (1-s)) (Ioo (0:ℝ) (1/2)) volume:=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp I1).mono_set
      (Ioo_subset_Ioo_right (by norm_num))
  have LL:Tendsto (fun s=>radialWeight (1-s)*F (1-s)) (𝓝[>] (0:ℝ)) (𝓝 (c^2)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s S0
    have T:1-s∈Ioo (0:ℝ) 1:=⟨sub_pos.mpr S0.2,by linarith only [S0.1]⟩
    have P:0<radialWeight (1-s):=div_pos (ang_pos T) (sq_pos_of_pos T.1)
    unfold F
    rw [E (1-s) T,div_pow,sq_sqrt P.le]
    field_simp [P.ne']
  have Z:c^2=0:=integrable_linearly_degenerate_flux_zero (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (0:ℝ)<8) I2 (fun t T=>physical_radial_weight_reflected_axis_upper T) LL
  have c0:c=0:=sq_eq_zero_iff.mp Z
  intro t T
  exact sub_eq_zero.mp ((E t T).trans c0)

#print axioms actual_zero_mode_shifted_flux_rigid
end AdS4CFT3.DiskQES.Angular

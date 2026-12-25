import AdS4CFT3.DiskQESAngularCubicSourceRimJet
import AdS4CFT3.DiskQESNonradialHarmonicMixing

/-!
# Actual generated cubic-source derivatives for a genuine Green harmonic

The radial cubic source differentiates the area flux, not just
its formal coefficient. With u the actual normalized harmonic
response, v its radial slope, and v′ the genuine second jet,
the derivative of A=(1−t²)v² is −2tv²+2(1−t²)vv′ and that of
B=n²u²/(1−t²) is n²[2uv(1−t²)+2tu²]/(1−t²)².
The source formula uses the exact sourced leading Jacobi
current, and is suitable for the weighted endpoint estimates.
-/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic Renyi.Disk AnnularRT

def radialEnergySlope (n : ℝ) (j : ℝ→ℝ) (t : ℝ) :=
  -2*t*(responseSlope n j t)^2+2*ang t*responseSlope n j t*deriv (responseSlope n j) t
def angularEnergySlope (n : ℝ) (j : ℝ→ℝ) (t : ℝ) :=
  n^2*(2*response n j t*responseSlope n j t*ang t+2*t*(response n j t)^2)/(ang t)^2

theorem actual_radial_energy_d {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (J : InteriorSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (modeRadialEnergy (responseSlope n j)) (radialEnergySlope n j t) t := by
  have A:HasDerivAt ang (-2*t) t:=by unfold ang;convert (((hasDerivAt_id' t).fun_pow 2).const_sub 1) using 1 <;>ring
  have B:=(response_slope_actual_diff N J T).hasDerivAt
  unfold modeRadialEnergy radialEnergySlope
  apply (A.fun_mul (B.fun_pow 2)).congr_deriv;ring

theorem actual_angular_energy_d {n : ℝ} {j : ℝ→ℝ} (J : InteriorSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (modeAngularEnergy n (response n j)) (angularEnergySlope n j t) t := by
  have A:HasDerivAt ang (-2*t) t:=by unfold ang;convert (((hasDerivAt_id' t).fun_pow 2).const_sub 1) using 1 <;>ring
  have B:=response_deriv n J T
  unfold modeAngularEnergy angularEnergySlope
  apply (((B.fun_pow 2).const_mul (n^2)).fun_div A (ang_pos T).ne').congr_deriv
  field_simp [(ang_pos T).ne'] <;>ring

theorem actual_leading_current_d {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (J : InteriorSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (fun x=>radialWeight x*responseSlope n j x) (n^2*w t*response n j t+j t) t := by
  apply (response_equation N J T).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  rw [(weights_agree x).1,(response_deriv n J X).deriv]

theorem generated_cubic_source_jet {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (J : InteriorSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    sourceOne n (response n j) (responseSlope n j) t=
      -((n^2*w t*response n j t+j t)*(3*modeRadialEnergy (responseSlope n j) t+
         modeAngularEnergy n (response n j) t)+
        radialWeight t*responseSlope n j t*(3*radialEnergySlope n j t+angularEnergySlope n j t))/8+
      n*angOne n (response n j) (responseSlope n j) t ∧
    sourceThree n (response n j) (responseSlope n j) t=
      -((n^2*w t*response n j t+j t)*(modeRadialEnergy (responseSlope n j) t-
         modeAngularEnergy n (response n j) t)+
        radialWeight t*responseSlope n j t*(radialEnergySlope n j t-angularEnergySlope n j t))/8+
      3*n*angThree n (response n j) (responseSlope n j) t := by
  have A:=actual_radial_energy_d N J T
  have B:=actual_angular_energy_d (n:=n) J T
  have P:=actual_leading_current_d N J T
  constructor
  · unfold sourceOne
    have E:radOne n (response n j) (responseSlope n j)=
      (fun x=>(-(fun y=>radialWeight y*responseSlope n j y)) x*
        (3*modeRadialEnergy (responseSlope n j) x+modeAngularEnergy n (response n j) x)/8):=by
      funext x;unfold radOne;simp only [Pi.neg_apply];ring
    rw [E,((P.neg.fun_mul ((A.const_mul 3).fun_add B)).div_const 8).deriv]
    simp only [Pi.neg_apply];ring
  · unfold sourceThree
    have E:radThree n (response n j) (responseSlope n j)=
      (fun x=>(-(fun y=>radialWeight y*responseSlope n j y)) x*
        (modeRadialEnergy (responseSlope n j) x-modeAngularEnergy n (response n j) x)/8):=by
      funext x;unfold radThree;simp only [Pi.neg_apply];ring
    rw [E,((P.neg.fun_mul (A.fun_sub B)).div_const 8).deriv]
    simp only [Pi.neg_apply];ring

#print axioms generated_cubic_source_jet
end AdS4CFT3.DiskQES.Angular

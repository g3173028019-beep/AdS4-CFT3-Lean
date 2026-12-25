import AdS4CFT3.DiskQESDipoleExteriorResponse
import AdS4CFT3.DiskQESNonradialTwoModeJets
import AdS4CFT3.DiskQESNonradialHarmonicMixing

/-!
# True interior second jet and nonlinear generated forcing of the dipole

A merely continuous leading compact-interior force gives a twice
differentiable dipole response on the physical interior. The true
Jacobi current equation determines the normalized second radial jet.
The actual cubic forcing is expressed using this jet and measured
geometric energies, allowing endpoint estimates without assuming
an independently differentiable forcing profile.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Dipole
open AnnularRT Harmonic

theorem dipole_radial_weight_deriv {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt radialWeight (-2/t^3) t := by
  have D:=hasDerivAt_id' t
  have E:=((D.fun_pow 2).const_sub 1).fun_div (D.fun_pow 2) (pow_ne_zero _ T.1.ne')
  unfold radialWeight ang
  apply E.congr_deriv;field_simp [T.1.ne'] <;>ring

theorem dipole_radial_C2 {j : ℝ→ℝ} (S : SplitDipoleSource j):Angular.radialC2 (response j) := by
  intro t T
  refine ⟨(dipole_response_deriv S T).differentiableAt,?_⟩
  have C:0<radialWeight t:=div_pos (gap_positive ⟨T.1.le,T.2⟩) (sq_pos_of_pos T.1)
  apply (((actual_weighted_dipole_equation S T).differentiableAt.div
    (dipole_radial_weight_deriv T).differentiableAt C.ne')).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  have NZ:radialWeight x≠0:=(div_pos (gap_positive ⟨X.1.le,X.2⟩) (sq_pos_of_pos X.1)).ne'
  change deriv (response j) x=radialWeight x*deriv (response j) x/radialWeight x
  field_simp [NZ]

theorem actual_dipole_slope_diff {j : ℝ→ℝ} (S : SplitDipoleSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    DifferentiableAt ℝ (responseSlope j) t := by
  apply ((dipole_radial_C2 S t T).2).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  exact (dipole_response_deriv S X).deriv.symm

theorem dipole_leading_current_d {j : ℝ→ℝ} (S : SplitDipoleSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (fun x=>radialWeight x*responseSlope j x)
      (angularWeight t*response j t+j t) t := by
  apply (actual_weighted_dipole_equation S T).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  rw [(dipole_response_deriv S X).deriv]

theorem dipole_second_jet {j : ℝ→ℝ} (S : SplitDipoleSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    deriv (responseSlope j) t/t=
      ((response j t/t^3)*t^2/(1-t^2)+t*j t+2*(responseSlope j t/t^2))/(1-t^2) := by
  have H:=((dipole_radial_weight_deriv T).fun_mul (actual_dipole_slope_diff S T).hasDerivAt).unique
    (dipole_leading_current_d S T)
  unfold radialWeight angularWeight ang at H
  field_simp [T.1.ne',(gap_positive ⟨T.1.le,T.2⟩).ne'] at H ⊢
  linear_combination H

theorem actual_dipole_second_rim {j : ℝ→ℝ} (J : Angular.InteriorSource j):
    Tendsto (fun t=>deriv (responseSlope j) t/t) (𝓝[>] (0:ℝ)) (𝓝 (2*rimAmplitude j)) := by
  obtain ⟨U,V⟩:=actual_dipole_leading_rim_jet J
  have X:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have C:Continuous (fun t:ℝ=>1-t^2):=by fun_prop
  have G:=C.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  norm_num at G
  have F:=J.continuous.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  have H:=(((U.mul (X.pow 2)).div G one_ne_zero).add (X.mul F)).add (V.const_mul 2)
  norm_num at H
  have L:=H.div G one_ne_zero
  rw [div_one] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
  exact (dipole_second_jet (compact_dipole_is_split J) T).symm

def radialEnergySlope (j : ℝ→ℝ) (t : ℝ) :=
  -2*t*(responseSlope j t)^2+2*ang t*responseSlope j t*deriv (responseSlope j) t
def angularEnergySlope (j : ℝ→ℝ) (t : ℝ) :=
  (2*response j t*responseSlope j t*ang t+2*t*(response j t)^2)/(ang t)^2

theorem dipole_radial_energy_d {j : ℝ→ℝ} (S : SplitDipoleSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (modeRadialEnergy (responseSlope j)) (radialEnergySlope j t) t := by
  have D:HasDerivAt ang (-2*t) t:=by unfold ang;convert (((hasDerivAt_id' t).fun_pow 2).const_sub 1) using 1 <;>ring
  unfold modeRadialEnergy radialEnergySlope
  apply (D.fun_mul ((actual_dipole_slope_diff S T).hasDerivAt.fun_pow 2)).congr_deriv;ring

theorem dipole_angular_energy_d {j : ℝ→ℝ} (S : SplitDipoleSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (modeAngularEnergy 1 (response j)) (angularEnergySlope j t) t := by
  have A:HasDerivAt ang (-2*t) t:=by unfold ang;convert (((hasDerivAt_id' t).fun_pow 2).const_sub 1) using 1 <;>ring
  unfold modeAngularEnergy angularEnergySlope
  apply ((((dipole_response_deriv S T).fun_pow 2).const_mul ((1:ℝ)^2)).fun_div A (ang_pos T).ne').congr_deriv
  field_simp [(ang_pos T).ne'] <;>ring

def generatedOne (j : ℝ→ℝ) := sourceOne 1 (response j) (responseSlope j)
def generatedThree (j : ℝ→ℝ) := sourceThree 1 (response j) (responseSlope j)

theorem dipole_generated_source_jet {j : ℝ→ℝ} (S : SplitDipoleSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    generatedOne j t=
      -((angularWeight t*response j t+j t)*(3*modeRadialEnergy (responseSlope j) t+
         modeAngularEnergy 1 (response j) t)+
        radialWeight t*responseSlope j t*(3*radialEnergySlope j t+angularEnergySlope j t))/8+
      angOne 1 (response j) (responseSlope j) t ∧
    generatedThree j t=
      -((angularWeight t*response j t+j t)*(modeRadialEnergy (responseSlope j) t-
         modeAngularEnergy 1 (response j) t)+
        radialWeight t*responseSlope j t*(radialEnergySlope j t-angularEnergySlope j t))/8+
      3*angThree 1 (response j) (responseSlope j) t := by
  have A:=dipole_radial_energy_d S T
  have B:=dipole_angular_energy_d S T
  have P:=dipole_leading_current_d S T
  constructor
  · unfold generatedOne sourceOne
    have E:radOne 1 (response j) (responseSlope j)=
      (fun x=>(-(fun y=>radialWeight y*responseSlope j y)) x*
        (3*modeRadialEnergy (responseSlope j) x+modeAngularEnergy 1 (response j) x)/8):=by
      funext x;unfold radOne;simp only [Pi.neg_apply];ring
    rw [E,((P.neg.fun_mul ((A.const_mul 3).fun_add B)).div_const 8).deriv]
    simp only [Pi.neg_apply];ring
  · unfold generatedThree sourceThree
    have E:radThree 1 (response j) (responseSlope j)=
      (fun x=>(-(fun y=>radialWeight y*responseSlope j y)) x*
        (modeRadialEnergy (responseSlope j) x-modeAngularEnergy 1 (response j) x)/8):=by
      funext x;unfold radThree;simp only [Pi.neg_apply];ring
    rw [E,((P.neg.fun_mul (A.fun_sub B)).div_const 8).deriv]
    simp only [Pi.neg_apply];ring

#print axioms dipole_second_jet
#print axioms dipole_generated_source_jet
end AdS4CFT3.DiskQES.Dipole

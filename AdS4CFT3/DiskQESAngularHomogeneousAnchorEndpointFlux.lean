import AdS4CFT3.DiskQESAngularHomogeneousAnchorMeasuredEnergy
import AdS4CFT3.DiskQESAngularWeightedRimResponse

/-!
# True boundary and axis limits of the regular homogeneous probe
For the actual boundary-source response U_q, q>0:
U_q(0⁺)=1, U_q(1⁻)=0, its actual physical p U_q′ tends
to zero at the axis, and t p U_q′ tends to −q² at the rim.
The last singular flux combines with any actual t³
normalizable height to give zero cross-boundary product.
In addition finite physical radial energy of the
corrected mode and actual weighted inverse-anchor
energy imply U_q u′ is integrable on the axis strip.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk AnnularRT

theorem positive_anchor_rim_height (q : ℕ):
    Tendsto (U (q:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have C:ContinuousAt (U (q:ℝ)) 0:=(UD (q:ℝ) (x:=0) le_rfl zero_lt_one).continuousAt
  have E:=C.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  rwa [U_zero] at E

theorem positive_anchor_axis_height {q : ℕ} (Q : 0<q):
    Tendsto (U (q:ℝ)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have N:0<(q:ℝ):=Nat.cast_pos.mpr Q
  have ⟨C,E,_,_⟩:=center N
  have L:=C.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ)≤𝓝 1)
  rwa [E] at L

theorem positive_anchor_axis_current {q : ℕ} (Q : 0<q):
    Tendsto (fun t=>radialWeight t*deriv (U (q:ℝ)) t) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have N:0<(q:ℝ):=Nat.cast_pos.mpr Q
  have R:ContinuousAt ratio 1:=(ratioD (x:=1) (by norm_num)).continuousAt
  have C:ContinuousAt (B (q:ℝ)) 1:=R.rpow_const (Or.inr (by positivity))
  have J0:ContinuousAt (J (q:ℝ)) 1:=by unfold J;fun_prop (disch:=norm_num)
  have Z:J (q:ℝ) 1=0:=by simp [J,B,ratio,Real.zero_rpow (ne_of_gt (half_pos N))]
  have E:=J0.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ)≤𝓝 1)
  rw [Z] at E
  apply E.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t T
  exact (current (q:ℝ) T.1 T.2).symm

theorem positive_anchor_scaled_rim_current (q : ℕ):
    Tendsto (fun t=>t*(radialWeight t*deriv (U (q:ℝ)) t)) (𝓝[>] (0:ℝ)) (𝓝 (-(q:ℝ)^2)) := by
  apply (scaled_J_rim (q:ℝ)).congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
  rw [show radialWeight t=p t by rfl,current (q:ℝ) T.1 T.2]

theorem actual_anchor_cross_radial_slope_axis_integrable {q : ℕ} (Q : 0<q) {u : ℝ→ℝ} (U0 : radialC2 u)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv u t)^2) (Ioo (0:ℝ) 1) volume):
    IntegrableOn (fun t=>U (q:ℝ) t*deriv u t) (Ioo (1/2:ℝ) 1) volume := by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  let ν:=volume.restrict (Ioo (1/2:ℝ) 1)
  have RC:ContinuousOn (fun t=>sqrt (radialWeight t)*deriv u t) (Ioo (0:ℝ) 1):=by
    intro t T
    exact (((jacobi_radial_weight_d T).continuousAt.sqrt).mul
      ((U0 t T).2.continuousAt)).continuousWithinAt
  have RI:Integrable (fun t=>(sqrt (radialWeight t)*deriv u t)^2) μ:=by
    apply R.congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    have P:0≤radialWeight t:=(div_pos (ang_pos T) (sq_pos_of_pos T.1)).le
    change radialWeight t*(deriv u t)^2=(sqrt (radialWeight t)*deriv u t)^2
    rw [mul_pow,sq_sqrt P]
  have RL:MemLp (fun t=>sqrt (radialWeight t)*deriv u t) 2 μ:=
    (memLp_two_iff_integrable_sq (RC.aestronglyMeasurable measurableSet_Ioo)).mpr RI
  have R0:MemLp (fun t=>sqrt (radialWeight t)*deriv u t) 2 ν:=
    RL.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left (by norm_num)) le_rfl)
  apply ((positive_anchor_inverse_radial_axis_memLp q Q).integrable_mul R0).congr
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (1/2:ℝ) 1) measurableSet_Ioo] with t T
  have T0:t∈Ioo (0:ℝ) 1:=⟨(by norm_num : (0:ℝ)<1/2).trans T.1,T.2⟩
  have P:0<radialWeight t:=div_pos (ang_pos T0) (sq_pos_of_pos T0.1)
  change (U (q:ℝ) t/sqrt (radialWeight t))*(sqrt (radialWeight t)*deriv u t)=U (q:ℝ) t*deriv u t
  field_simp [(sqrt_pos.mpr P).ne']

#print axioms actual_anchor_cross_radial_slope_axis_integrable
end AdS4CFT3.DiskQES.Angular

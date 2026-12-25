import AdS4CFT3.HydroElectricRNFiniteKExtremalTransverseEFCovariant
import AdS4CFT3.HydroElectricRNFiniteKPolarUVActualCubicCore
import AdS4CFT3.HydroElectricRNFiniteKPolarQuadratureInput
/-!
# Actual extremal transverse physical UV normalizable metric data

The same true three-source Schwarzschild/EF field has genuine
right boundary derivatives and integrated metric cubic
coefficients. Unlike a formal master trace assignment, this
derives the stress normal data directly from the actual
metric constraints, optical rephasing and true radial
quadrature. The charged Ward contact proportional to n A₀
is retained, including for arbitrary shear metric source.
-/
noncomputable section
set_option maxHeartbeats 400000
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.ComponentCompat Polar.Extremal

lemma actual_extremal_canonical_boundary {s:ℂ} {Y D:ℝ→ℂ}
    (C:ContinuousOn Y (Icc 0 1)) (E:ContinuousOn D (Icc 0 1))
    (H:∀u∈Ioo (0:ℝ) 1,HasDerivAt Y (D u) u):
    HasDerivWithinAt (fieldSch 3 s Y) (canonical s Y D) (Ici 0) 0:=by
  have Yd:=boundary_derivative (C.mono Ico_subset_Icc_self) (E.mono Ico_subset_Icc_self) H
  have F:HasDerivAt (phase 3 s) (-s) 0:=by
    simpa [f,phase,depth] using ext_phaseD (show (0:ℝ)∈Ico 0 1 by norm_num) s
  apply (F.hasDerivWithinAt.fun_mul Yd).congr_deriv
  unfold canonical
  simp [phase,depth]
  ring

lemma ext_fieldSch_boundary_value (s:ℂ) (Y:ℝ→ℂ):fieldSch 3 s Y 0=Y 0:=by
  unfold fieldSch phase depth
  simp

def extAxialTimeRate (k n:ℝ) (s:ℂ) (Y A:ℝ→ℂ) (u:ℝ):ℂ:=
  -(k:ℂ)*fieldSch 3 s Y u+(n:ℂ)*(u:ℂ)*fieldSch 3 s A u
def extAxialSpaceRate (s:ℂ) (Y:ℝ→ℂ) (u:ℝ):ℂ:=
  ω s*fieldSch 3 s Y u/(f 3 u:ℂ)

def extTimeMetricCubic (k n:ℝ) (s:ℂ) (Y D A:ℝ→ℂ):ℂ:=
  (-(k:ℂ)*canonical s Y D+(n:ℂ)*A 0)/3
def extSpaceMetricCubic (s:ℂ) (Y D:ℝ→ℂ):ℂ:=ω s*canonical s Y D/3

lemma ext_axial_time_rate_UV {k n:ℝ} {s:ℂ} {Y D A DA:ℝ→ℂ}
    (M:MixedEF 3 (k^2) (k*n) s Y D A DA):
    HasDerivWithinAt (extAxialTimeRate k n s Y A) (3*extTimeMetricCubic k n s Y D A) (Ici 0) 0:=by
  have YD:=actual_extremal_canonical_boundary (s:=s) M.fieldC M.shearC
    (fun u U=>(M.equation u U).choose_spec.choose_spec.1)
  have AD:=actual_extremal_canonical_boundary (s:=s) M.photonC M.electricC
    (fun u U=>(M.equation u U).choose_spec.choose_spec.2.1)
  have x:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 0:=(hasDerivAt_id' (0:ℝ)).ofReal_comp
  apply ((YD.const_mul (-(k:ℂ))).fun_add ((x.hasDerivWithinAt.const_mul (n:ℂ)).fun_mul AD)).congr_deriv
  rw [ext_fieldSch_boundary_value]
  unfold extTimeMetricCubic
  norm_num
  ring

lemma ext_axial_space_rate_UV {K m:ℝ} {s:ℂ} {Y D A DA:ℝ→ℂ}
    (M:MixedEF 3 K m s Y D A DA):
    HasDerivWithinAt (extAxialSpaceRate s Y) (3*extSpaceMetricCubic s Y D) (Ici 0) 0:=by
  have YD:=actual_extremal_canonical_boundary (s:=s) M.fieldC M.shearC
    (fun u U=>(M.equation u U).choose_spec.choose_spec.1)
  have F:HasDerivAt (fun u:ℝ=>(f 3 u:ℂ)) 0 0:=by simpa [fp] using (fp_is_deriv 3 0).ofReal_comp
  have f0:(f 3 0:ℂ)≠0:=by norm_num [f]
  apply ((YD.const_mul (ω s)).fun_div F.hasDerivWithinAt f0).congr_deriv
  simp [f,extSpaceMetricCubic]
  ring

lemma ext_spaceField_continuous {s X0:ℂ} {Y:ℝ→ℂ}
    (C:ContinuousOn Y (Ico 0 1)):ContinuousOn (spaceField 3 s X0 Y) (Ico 0 1):=
  continuousOn_const.add (primitive_continuous (ext_spaceSlopeC (s:=s) C))

lemma ext_momSch_continuous {s:ℂ} {Y D:ℝ→ℂ} (C:ContinuousOn Y (Icc 0 1))
    (E:ContinuousOn D (Icc 0 1)):ContinuousOn (momSch 3 s Y D) (Ico 0 1):=by
  have FC:ContinuousOn (fun u:ℝ=>(f 3 u:ℂ)) (Ico 0 1):=
    fun u _=>(fp_is_deriv 3 u).ofReal_comp.continuousAt.continuousWithinAt
  have PC:ContinuousOn (phase 3 s) (Ico 0 1):=fun u U=>(ext_phaseD U s).continuousAt.continuousWithinAt
  exact PC.mul ((FC.mul (E.mono Ico_subset_Icc_self)).sub ((C.mono Ico_subset_Icc_self).const_mul s))

lemma ext_timeField_continuous {k:ℝ} {s X0:ℂ} {Y P:ℝ→ℂ}
    (C:ContinuousOn Y (Ico 0 1)) (E:ContinuousOn P (Ico 0 1)):
    ContinuousOn (timeField 3 k s X0 Y P) (Ico 0 1):=by
  have FC:ContinuousOn (fun u:ℝ=>(f 3 u:ℂ)) (Ico 0 1):=
    fun u _=>(fp_is_deriv 3 u).ofReal_comp.continuousAt.continuousWithinAt
  have XC:ContinuousOn (fun u:ℝ=>(u:ℂ)) (Ico 0 1):=Complex.continuous_ofReal.continuousOn
  exact (((FC.mul C).sub (XC.mul E)).sub ((ext_spaceField_continuous (s:=s) (X0:=X0) C).const_mul (ω s))).div_const (k:ℂ)

theorem ext_actual_transverse_cubic {k n:ℝ} {s X0:ℂ} {Y D A DA:ℝ→ℂ}
    (hk:k≠0) (ch:n^2=12) (M:MixedEF 3 (k^2) (k*n) s Y D A DA):
    let YS:=fieldSch 3 s Y
    let AS:=fieldSch 3 s A
    let P:=momSch 3 s Y D
    let T:=timeField 3 k s X0 YS P
    let X:=spaceField 3 s X0 YS
    HasDerivWithinAt AS (canonical s A DA) (Ici 0) 0∧
    Tendsto (fun u:ℝ=>(T u-T 0+(k:ℂ)*Y 0*(u:ℂ)^2/2)/(u:ℂ)^3)
      (𝓝[>](0:ℝ)) (𝓝 (extTimeMetricCubic k n s Y D A))∧
    Tendsto (fun u:ℝ=>(X u-X 0-ω s*Y 0*(u:ℂ)^2/2)/(u:ℂ)^3)
      (𝓝[>](0:ℝ)) (𝓝 (extSpaceMetricCubic s Y D))∧
    ω s*extTimeMetricCubic k n s Y D A+(k:ℂ)*extSpaceMetricCubic s Y D=
      (n:ℂ)*ω s*A 0/3:=by
  dsimp only
  let YS:=fieldSch 3 s Y
  let AS:=fieldSch 3 s A
  let P:=momSch 3 s Y D
  let T:=timeField 3 k s X0 YS P
  let X:=spaceField 3 s X0 YS
  have C:=ext_fieldSch_cont (s:=s) M.fieldC
  have TC:=ext_timeField_continuous (k:=k) (s:=s) (X0:=X0) C (ext_momSch_continuous (s:=s) M.fieldC M.shearC)
  have XC:=ext_spaceField_continuous (s:=s) (X0:=X0) C
  have E:=ext_reconstructed_axial (X0:=X0) hk (by norm_num [ch]) (ext_mixedSchwarz M) C
  have TD:∀u∈Ioo (0:ℝ) 1,HasDerivAt T ((u:ℂ)*extAxialTimeRate k n s Y A u) u:=by
    intro u U
    apply (E.timeD u U).congr_deriv
    unfold timeSlope extAxialTimeRate
    push_cast;ring
  have XD:∀u∈Ioo (0:ℝ) 1,HasDerivAt X ((u:ℂ)*extAxialSpaceRate s Y u) u:=by
    intro u U
    apply (E.spaceD u U).congr_deriv
    unfold spaceSlope extAxialSpaceRate
    ring
  have t0:extAxialTimeRate k n s Y A 0=2*(-(k:ℂ)*Y 0/2):=by simp [extAxialTimeRate,ext_fieldSch_boundary_value];ring
  have x0:extAxialSpaceRate s Y 0=2*(ω s*Y 0/2):=by simp [extAxialSpaceRate,ext_fieldSch_boundary_value,f];ring
  have Ct:=complex_cubic_from_rate TC TD t0 (ext_axial_time_rate_UV M)
  have Cx:=complex_cubic_from_rate XC XD x0 (ext_axial_space_rate_UV M)
  refine ⟨actual_extremal_canonical_boundary M.photonC M.electricC
    (fun u U=>(M.equation u U).choose_spec.choose_spec.2.1),?_,?_,?_⟩
  · apply Ct.congr'
    filter_upwards [] with u
    ring
  · apply Cx.congr'
    filter_upwards [] with u
    ring
  · unfold extTimeMetricCubic extSpaceMetricCubic
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

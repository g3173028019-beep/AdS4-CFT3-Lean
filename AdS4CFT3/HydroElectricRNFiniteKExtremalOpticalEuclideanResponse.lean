import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalEuclideanLimit
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticResponse
/-!
# Actual normalized extremal optical Euclidean pole residue

The comparison estimate is upgraded to the exact complex
response along the strict positive real Laplace ray by
conjugate uniqueness. The unit-source physical canonical
photon coefficient is L'(0)−r, with the homogeneous metric
source set to zero. Its negative divided by r has unit
Euclidean simple-pole residue at r=0. This is a rigorous
actual-radial static matching statement at exact extremality;
no assertion of analytic extension or real-axis delta peak
is made by this limit alone.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology ComplexConjugate
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

lemma euclidean_optical_conjugate {r:ℝ} {Y D:ℝ→ℂ} (A:RegularEF 3 0 0 (r:ℂ) Y D):
    RegularEF 3 0 0 (r:ℂ) (fun u=>conj (Y u)) (fun u=>conj (D u)):=by
  refine ⟨Complex.continuous_conj.comp_continuousOn A.fieldC,
    Complex.continuous_conj.comp_continuousOn A.slopeC,?_⟩
  intro u U
  obtain ⟨Z,P,Q,H⟩:=A.equation u U
  refine ⟨conj Z,Polar.Extremal.static_conj_jet P,Polar.Extremal.static_conj_jet Q,?_⟩
  have E:=congrArg (fun z:ℂ=>conj z) H
  simpa only [map_zero,map_mul,map_add,map_sub,map_ofNat,Complex.conj_ofReal] using E

lemma euclidean_optical_slope_real {r:ℝ} (r0:0<r) {Y D:ℝ→ℂ}
    (A:RegularEF 3 0 0 (r:ℂ) Y D) (src:Y 0=1):(D 0).im=0:=by
  have rt:rootEq 3 0 0:=by unfold rootEq;norm_num
  have S:0≤(r:ℂ).re:=by simpa using r0.le
  have s0:(r:ℂ)≠0:=ofReal_ne_zero.mpr r0.ne'
  have e:conj (Y 0)=Y 0:=by rw [src,map_one]
  have E:=axial_arbitrary_regular_unique (by norm_num:0≤(0:ℝ)) rt S s0 (euclidean_optical_conjugate A) A e
  have D0:conj (D 0)=D 0:=slope_eqOn (euclidean_optical_conjugate A) A E (by norm_num)
  have H:=congrArg Complex.im D0
  simp only [Complex.conj_im] at H
  linarith

def euclideanOpticalField (r:ℝ) (r0:0<r):ℝ→ℂ:=
  Classical.choose (actual_extremal_optical_euclidean_limit r0)
def euclideanOpticalSlope (r:ℝ) (r0:0<r):ℝ→ℂ:=
  Classical.choose (Classical.choose_spec (actual_extremal_optical_euclidean_limit r0))
lemma euclideanOptical_spec (r:ℝ) (r0:0<r):
    RegularEF 3 0 0 (r:ℂ) (euclideanOpticalField r r0) (euclideanOpticalSlope r r0)∧
    euclideanOpticalField r r0 0=1 ∧
    -1≤(euclideanOpticalSlope r r0 0).re∧(euclideanOpticalSlope r r0 0).re≤ -1+8*r:=by
  obtain ⟨A,src,_,L,U,_⟩:=Classical.choose_spec (Classical.choose_spec (actual_extremal_optical_euclidean_limit r0))
  exact ⟨A,src,L,U⟩

def euclideanBoundarySlope (r:ℝ):ℂ:=
  if h:0<r then euclideanOpticalSlope r h 0 else -1

lemma euclidean_boundary_slope_bounds {r:ℝ} (r0:0<r):
    (euclideanBoundarySlope r).im=0 ∧
    -1≤(euclideanBoundarySlope r).re ∧ (euclideanBoundarySlope r).re≤ -1+8*r:=by
  obtain ⟨A,src,L,U⟩:=euclideanOptical_spec r r0
  rw [euclideanBoundarySlope,dif_pos r0]
  exact ⟨euclidean_optical_slope_real r0 A src,L,U⟩

theorem true_euclidean_boundary_slope_tendsto:
    Tendsto euclideanBoundarySlope (𝓝[>](0:ℝ)) (𝓝 (-1:ℂ)):=by
  apply Metric.tendsto_nhds.2
  intro ε ε0
  filter_upwards [Ioo_mem_nhdsGT (show 0<ε/8 by positivity)] with r R
  obtain ⟨I,L,U⟩:=euclidean_boundary_slope_bounds R.1
  have E:euclideanBoundarySlope r-(-1:ℂ)=(((euclideanBoundarySlope r).re+1:ℝ):ℂ):=by
    apply Complex.ext <;> simp [I] <;>ring
  rw [dist_eq_norm,E,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  linarith [R.2]

def euclideanCanonicalOptical (r:ℝ):ℂ:=euclideanBoundarySlope r-(r:ℂ)
def euclideanOpticalConductivity (r:ℝ):ℂ:= -euclideanCanonicalOptical r/(r:ℂ)

theorem true_euclidean_canonical_static_match:
    Tendsto euclideanCanonicalOptical (𝓝[>](0:ℝ)) (𝓝 (-1:ℂ)):=by
  have E:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have H:ContinuousAt (fun r:ℝ=>(r:ℂ)) 0:=Complex.continuous_ofReal.continuousAt
    simpa using H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have T:=true_euclidean_boundary_slope_tendsto.sub E
  simp only [sub_zero] at T
  apply T.congr'
  filter_upwards [] with r
  rfl

theorem true_euclidean_optical_pole_residue:
    Tendsto (fun r:ℝ=>(r:ℂ)*euclideanOpticalConductivity r) (𝓝[>](0:ℝ)) (𝓝 (1:ℂ)):=by
  have T:=true_euclidean_canonical_static_match.neg
  simp only [neg_neg] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with r R
  have h:(r:ℂ)≠0:=ofReal_ne_zero.mpr (show 0<r from R).ne'
  unfold euclideanOpticalConductivity
  field_simp [h]

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

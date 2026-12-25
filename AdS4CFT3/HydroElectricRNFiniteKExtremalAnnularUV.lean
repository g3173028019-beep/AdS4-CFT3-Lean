import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularAnalytic
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialResponseMatrix
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalRegularInverse
/-!
# Actual extremal finite-momentum axial Dirichlet and polar Robin
master response curves on the nonzero causal frequency domain

The same real radial solution selected by the annular
Volterra proof provides the actual source and normal
derivative integral. Normalization by the checked nonzero
physical Dirichlet or Robin source yields genuine analytic
retarded responses and closed relative continuity at
every nonzero imaginary-frequency axis point.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

def annularUVField (A:ExtremalLoadData) (H s:ℂ):ℂ:=annularSelected A H s 1
def annularUVSlope (A:ExtremalLoadData) (H s:ℂ):ℂ:=
  -inner 0 1 (w 3 s) A.V (annularSelected A H s) 1

lemma annular_UV_field_hol (A:ExtremalLoadData) (H:ℂ):
    DifferentiableOn ℂ (annularUVField A H) openRight:=annular_field_hol A H (by norm_num)
lemma annular_UV_field_closed (A:ExtremalLoadData) (H:ℂ):
    ContinuousOn (annularUVField A H) closedPuncturedRight:=annular_field_closed A H (by norm_num)

lemma annular_UV_slope_hol_on (A:ExtremalLoadData) (H:ℂ) {δ:ℝ} (d:0<δ):
    DifferentiableOn ℂ (annularUVSlope A H) (separatedOpen δ):=by
  apply DifferentiableOn.neg
  change DifferentiableOn ℂ (fun s=>inner 0 1 (annularWeight true s) A.V (annularSelected A H s) 1) (separatedOpen δ)
  exact annular_inner_hol A true (B:=annularAmplitudeCap A δ H) (by norm_num)
    (fun s S=>(annular_selected_spec A H (separated_to_punctured d (separated_open_closed δ S))).continuous)
    (fun y Y=>(annular_field_hol A H ⟨Y.1.le,Y.2⟩).mono (fun _ S=>S.1))
    (fun s S y Y=>annular_selected_cap A H d (separated_open_closed δ S) ⟨Y.1.le,Y.2⟩)

lemma annular_UV_slope_closed_on (A:ExtremalLoadData) (H:ℂ) {δ:ℝ} (d:0<δ):
    ContinuousOn (annularUVSlope A H) (separatedClosed δ):=by
  apply ContinuousOn.neg
  change ContinuousOn (fun s=>inner 0 1 (annularWeight true s) A.V (annularSelected A H s) 1) (separatedClosed δ)
  exact annular_inner_closed A true (B:=annularAmplitudeCap A δ H) (by norm_num)
    (fun s S=>(annular_selected_spec A H (separated_to_punctured d S)).continuous)
    (fun y Y=>(annular_field_closed A H ⟨Y.1.le,Y.2⟩).mono (fun _ T=>separated_to_punctured d T))
    (fun s S y Y=>annular_selected_cap A H d S ⟨Y.1.le,Y.2⟩)

theorem annular_UV_slope_hol (A:ExtremalLoadData) (H:ℂ):
    DifferentiableOn ℂ (annularUVSlope A H) openRight:=by
  intro s S
  have s0:s≠0:=by intro e;subst s;exact (show ¬(0:ℂ)∈openRight by simp [openRight]) S
  let δ:=‖s‖/2
  have d:0<δ:=div_pos (norm_pos_iff.mpr s0) (by norm_num)
  have N:δ<‖s‖:=by unfold δ;linarith [norm_pos_iff.mpr s0]
  have W:s∈separatedOpen δ:=⟨S,N⟩
  exact (((annular_UV_slope_hol_on A H d) s W).differentiableAt
    ((separated_open_open δ).mem_nhds W)).differentiableWithinAt

theorem annular_UV_slope_closed (A:ExtremalLoadData) (H:ℂ):
    ContinuousOn (annularUVSlope A H) closedPuncturedRight:=by
  intro s S
  have s0:s≠0:=by simpa using S.2
  let δ:=‖s‖/2
  have d:0<δ:=div_pos (norm_pos_iff.mpr s0) (by norm_num)
  have N:δ<‖s‖:=by unfold δ;linarith [norm_pos_iff.mpr s0]
  have W:s∈separatedClosed δ:=⟨S.1,N.le⟩
  apply ((annular_UV_slope_closed_on A H d) s W).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_norm).mem_nhds N)] with t T U
  exact ⟨T.1,U.le⟩

def axialAnnularData (K c:ℝ):ExtremalLoadData:=
  ⟨load 3 K c,vCap 3 K c,by unfold vCap;positivity,(axial_load_continuous K c).continuousOn,
    fun x X=>by
      unfold load
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact potential_bound (by norm_num) ⟨(reverse_chart X).1,(reverse_chart X).2.le⟩⟩

def polarAnnularData {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c):ExtremalLoadData:=by
  let C:=ext_load_continuous K0 rt
  let M:=Classical.choose (isCompact_Icc.bddAbove_image C.norm)
  have H:=Classical.choose_spec (isCompact_Icc.bddAbove_image C.norm)
  exact ⟨Polar.loadP 3 K c,max M 0,le_max_right _ _,C.mono Ioc_subset_Icc_self,
    fun x X=>(H ⟨x,⟨X.1.le,X.2⟩,rfl⟩).trans (le_max_left _ _)⟩

def extAxialAnnularGreen (K c:ℝ) (s:ℂ):ℂ:=
  annularUVSlope (axialAnnularData K c) 1 s/annularUVField (axialAnnularData K c) 1 s-s
def extPolarAnnularRobin {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c) (s:ℂ):ℂ:=
  annularUVSlope (polarAnnularData K0 rt) 1 s+((c/K:ℝ)-s)*annularUVField (polarAnnularData K0 rt) 1 s
def extPolarAnnularGreen {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c) (s:ℂ):ℂ:=
  annularUVField (polarAnnularData K0 rt) 1 s/extPolarAnnularRobin K0 rt s

lemma axial_annular_source_ne {K c:ℝ} (K0:0≤K) (rt:rootEq 3 K c) {s:ℂ}
    (S:s∈closedPuncturedRight):annularUVField (axialAnnularData K c) 1 s≠0:=by
  have A:=annular_selected_spec (axialAnnularData K c) 1 S
  exact axial_ext_src_nonzero K0 rt S.1 (by simpa using S.2) one_ne_zero A

lemma polar_annular_source_identification {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c) (s:ℂ):
    extPolarAnnularRobin K0 rt s=extRobin K c s (annularSelected (polarAnnularData K0 rt) 1 s):=by
  change -inner 0 1 (w 3 s) (Polar.loadP 3 K c) (annularSelected (polarAnnularData K0 rt) 1 s) 1 + _ = _
  unfold extRobin extLightMomentum
  rw [threshold_weight_boundary,div_one]
  rfl

lemma polar_annular_source_ne {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c) {s:ℂ}
    (S:s∈closedPuncturedRight):extPolarAnnularRobin K0 rt s≠0:=by
  rw [polar_annular_source_identification]
  exact ext_robin_nonzero K0 rt S.1 (by simpa using S.2) one_ne_zero
    (annular_selected_spec (polarAnnularData K0 rt) 1 S)

lemma openRight_punctured:openRight⊆closedPuncturedRight:=by
  intro s S
  refine ⟨open_closed S,?_⟩
  intro Z
  have E:s=0:=by simpa using Z
  subst s
  exact (show ¬(0:ℂ)∈openRight by simp [openRight]) S

theorem ext_axial_annular_green_regular {K c:ℝ} (K0:0≤K) (rt:rootEq 3 K c):
    DifferentiableOn ℂ (extAxialAnnularGreen K c) openRight∧
      ContinuousOn (extAxialAnnularGreen K c) closedPuncturedRight:=by
  let A:=axialAnnularData K c
  exact ⟨((annular_UV_slope_hol A 1).div (annular_UV_field_hol A 1)
    (fun s S=>axial_annular_source_ne K0 rt (openRight_punctured S))).sub differentiableOn_id,
    ((annular_UV_slope_closed A 1).div (annular_UV_field_closed A 1)
      (fun s S=>axial_annular_source_ne K0 rt S)).sub continuousOn_id⟩

theorem ext_polar_annular_green_regular {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c):
    DifferentiableOn ℂ (extPolarAnnularGreen K0 rt) openRight∧
      ContinuousOn (extPolarAnnularGreen K0 rt) closedPuncturedRight:=by
  let A:=polarAnnularData K0 rt
  have Nh:DifferentiableOn ℂ (extPolarAnnularRobin K0 rt) openRight:=
    (annular_UV_slope_hol A 1).add (((differentiableOn_const ((c/K:ℝ):ℂ)).sub differentiableOn_id).mul
      (annular_UV_field_hol A 1))
  have Nc:ContinuousOn (extPolarAnnularRobin K0 rt) closedPuncturedRight:=
    (annular_UV_slope_closed A 1).add ((continuousOn_const.sub continuousOn_id).mul (annular_UV_field_closed A 1))
  exact ⟨(annular_UV_field_hol A 1).div Nh
      (fun s S=>polar_annular_source_ne K0 rt (openRight_punctured S)),
    (annular_UV_field_closed A 1).div Nc (fun s S=>polar_annular_source_ne K0 rt S)⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

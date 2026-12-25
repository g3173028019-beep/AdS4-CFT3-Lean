import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusExteriorMatrix
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusLocalPhysical
/-!
# Actual parameter-analytic RN exterior germ and UV readout
At a positive matching point r inside the proven horizon
convergence radius, initialize the finite actual radial
Cauchy problem with the genuine analytic horizon field
and slope. The affine physical RN matrix gives an analytic
family of trajectories on the entire [r,1] interval.
Its x=1 value and derivative, i.e. the original u=0
source and canonical derivative, are analytic functions
of s near any point of the crossing disk. This is a local
analytic UV germ, before proving it is the same normalized
ingoing branch as the original causal construction.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer

def rnHorizonSeed (a K c r:ℝ) (H s:ℂ):Fin 5 → ℂ:=
  fun i=>if i=0 then frobField a K c s H (r:ℂ) else if i=1 then frobFirst a K c s H (r:ℂ) else 0

lemma rnHorizonSeed_value (a K c r:ℝ) (H s:ℂ):
    rnHorizonSeed a K c r H s 0=frobField a K c s H (r:ℂ)∧
    rnHorizonSeed a K c r H s 1=frobFirst a K c s H (r:ℂ):=by
  simp [rnHorizonSeed]

lemma rn_horizon_field_analyticAt {a K c:ℝ} (hot:a<3) {s₀ H z:ℂ}
    (S:s₀∈frobOpenDisk a) (Z:‖z‖≤frobRadius a K c):
    AnalyticAt ℂ (fun s=>frobField a K c s H z) s₀:=by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(frobOpenDisk_isOpen a).mem_nhds S] with s P
  exact (frob_field_parameter_holomorphic hot Z).differentiableAt
    ((frobOpenDisk_isOpen a).mem_nhds P)

lemma rn_horizon_first_analyticAt {a K c:ℝ} (hot:a<3) {s₀ H z:ℂ}
    (S:s₀∈frobOpenDisk a) (Z:‖z‖≤frobRadius a K c):
    AnalyticAt ℂ (fun s=>frobFirst a K c s H z) s₀:=by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(frobOpenDisk_isOpen a).mem_nhds S] with s P
  exact (frob_first_parameter_holomorphic hot Z).differentiableAt
    ((frobOpenDisk_isOpen a).mem_nhds P)

theorem rnHorizonSeed_analytic {a K c r:ℝ} (hot:a<3) (R0:0<r) (R:r<frobRadius a K c)
    {s₀ H:ℂ} (S:s₀∈frobOpenDisk a):
    AnalyticAt ℂ (rnHorizonSeed a K c r H) s₀:=by
  have Z:‖(r:ℂ)‖≤frobRadius a K c:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos R0];exact R.le
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · simpa [rnHorizonSeed] using (rn_horizon_field_analyticAt (H:=H) hot S Z)
  · simpa [rnHorizonSeed] using (rn_horizon_first_analyticAt (H:=H) hot S Z)
  all_goals simpa [rnHorizonSeed] using (analyticAt_const (v:=(0:ℂ)) (x:=s₀))

def extField {r:ℝ} (R:r≤1) (w:Traj r 1) (x:ℝ):ℂ:=extRad R w x 0
def extSlope {r:ℝ} (R:r≤1) (w:Traj r 1) (x:ℝ):ℂ:=extRad R w x 1

structure RNExteriorOn (a K c r:ℝ) (s H:ℂ) (Y D:ℝ→ℂ):Prop where
  fieldC:Continuous Y
  slopeC:Continuous D
  initialY:Y r=horizonFieldReal a K c s H r
  initialD:D r=horizonSlopeReal a K c s H r
  equation:∀x∈Ioo r (1:ℝ),∃Z:ℂ,HasDerivAt Y (D x) x∧HasDerivAt D Z x∧
    (horizonPoly a x:ℂ)*Z+((horizonPolySlope a x:ℂ)+2*s)*D x-
      (horizonPotential a K c x:ℂ)*Y x=0

theorem rnExterior_actual {a K c r:ℝ} (ha:0≤a) (hot:a<3) (R0:0<r) (R1:r≤1)
    {s H:ℂ} {w:Traj r 1}
    (I:w ⟨r,⟨le_rfl,R1⟩⟩=rnHorizonSeed a K c r H s)
    (E:∀(x:ℝ)(X:x∈Ioo r (1:ℝ)),
      HasDerivAt (extRad R1 w)
        (rnExteriorMatrix a K c r ha hot R0 s ⟨x,Ioo_subset_Icc_self X⟩
          (w ⟨x,Ioo_subset_Icc_self X⟩)) x):
    RNExteriorOn a K c r s H (extField R1 w) (extSlope R1 w):=by
  have C:=extRad_cont R1 w
  refine ⟨continuous_pi_iff.mp C 0,continuous_pi_iff.mp C 1,?_,?_,?_⟩
  · unfold extField horizonFieldReal
    rw [extRad_at w ⟨le_rfl,R1⟩,I]
    exact (rnHorizonSeed_value a K c r H s).1
  · unfold extSlope horizonSlopeReal
    rw [extRad_at w ⟨le_rfl,R1⟩,I]
    exact (rnHorizonSeed_value a K c r H s).2
  · intro x X
    let W:=w ⟨x,Ioo_subset_Icc_self X⟩
    let Z:=((horizonPotential a K c x:ℂ)*W 0-
       ((horizonPolySlope a x:ℂ)+2*s)*W 1)/(horizonPoly a x:ℂ)
    have T:=hasDerivAt_pi.mp (E x X)
    have A:=T 0
    have B:=T 1
    rw [rnExterior_row0] at A
    rw [rnExterior_row1] at B
    have Y0:extField R1 w x=W 0:=by unfold extField;rw [extRad_at w (Ioo_subset_Icc_self X)]
    have D0:extSlope R1 w x=W 1:=by unfold extSlope;rw [extRad_at w (Ioo_subset_Icc_self X)]
    refine ⟨Z,?_,?_,?_⟩
    · rw [D0]
      exact A
    · exact B
    · rw [Y0,D0]
      unfold Z
      have f0:(horizonPoly a x:ℂ)≠0:=
        ofReal_ne_zero.mpr (horizon_poly_exterior_positive ha hot R0 ⟨x,Ioo_subset_Icc_self X⟩).ne'
      field_simp [f0] <;>ring

theorem actual_rn_analytic_exterior_germ {a K c r:ℝ} (ha:0≤a) (hot:a<3)
    (R0:0<r) (R1:r<1) (R:r<frobRadius a K c) {s₀ H:ℂ} (S:s₀∈frobOpenDisk a):
    ∃W:ℂ→Traj r 1,AnalyticAt ℂ W s₀∧∀ᶠ s in 𝓝 s₀,
      RNExteriorOn a K c r s H (extField R1.le (W s)) (extSlope R1.le (W s)):=by
  obtain ⟨W,A,B⟩:=finite_exterior_germ R1.le
    (rnExterior_action_entire a K c r ha hot R0 s₀) (rnHorizonSeed_analytic hot R0 R S)
  refine ⟨W,A,?_⟩
  filter_upwards [B] with s I
  exact rnExterior_actual ha hot R0 R1.le I.1 I.2

def rnUVSource {r:ℝ} (R:r≤1) (w:Traj r 1):ℂ:=w ⟨1,⟨R,le_rfl⟩⟩ 0
def rnUVCanonical {r:ℝ} (R:r≤1) (s:ℂ) (w:Traj r 1):ℂ:=
  -w ⟨1,⟨R,le_rfl⟩⟩ 1-s*rnUVSource R w

theorem rnUVSource_analytic {r:ℝ} (R:r≤1) {s₀:ℂ} {W:ℂ→Traj r 1}
    (A:AnalyticAt ℂ W s₀):AnalyticAt ℂ (fun s=>rnUVSource R (W s)) s₀:=by
  have B:=((ContinuousMap.evalCLM ℂ (⟨1,⟨R,le_rfl⟩⟩:Icc r (1:ℝ))).analyticAt _).comp A
  exact analyticAt_pi_iff.mp B 0

theorem rnUVCanonical_analytic {r:ℝ} (R:r≤1) {s₀:ℂ} {W:ℂ→Traj r 1}
    (A:AnalyticAt ℂ W s₀):AnalyticAt ℂ (fun s=>rnUVCanonical R s (W s)) s₀:=by
  have B:=((ContinuousMap.evalCLM ℂ (⟨1,⟨R,le_rfl⟩⟩:Icc r (1:ℝ))).analyticAt _).comp A
  have D:=analyticAt_pi_iff.mp B (1:Fin 5)
  exact D.neg.sub (analyticAt_id.mul (rnUVSource_analytic R A))

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

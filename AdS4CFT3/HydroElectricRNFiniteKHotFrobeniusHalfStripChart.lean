import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusHalfStripGlue
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusFrequencyChart
/-!
# Analytic unit-horizon solution on the entire hot nonresonant half-strip

The same true normalized incoming solution and the exact exterior
Volterra operator now admit a chart around every finite s in
Re s > −κ/4. The source/readout are actual UV boundary values of
one regular global radial solution. No absolute-frequency bound is
needed. This includes the full real Fourier axis and a complex
neighborhood of every point on it.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 100000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer

lemma incoming_seed_analytic {a K c r:ℝ} (hot:a<3) (R0:0<r) (R:r<frobRadius a K c)
    {s H:ℂ} (S:s∈incomingOpenHalfStrip a):
    AnalyticAt ℂ (rnHorizonSeed a K c r H) s := by
  have X:‖(r:ℂ)‖≤frobRadius a K c:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos R0];exact R.le
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · simpa [rnHorizonSeed] using incoming_analyticAt_of_differentiableOn
      (incoming_field_holomorphic (H:=H) hot X) S
  · simpa [rnHorizonSeed] using incoming_analyticAt_of_differentiableOn
      (incoming_first_holomorphic (H:=H) hot X) S
  all_goals simpa [rnHorizonSeed] using (analyticAt_const (v:=(0:ℂ)) (x:=s))

open AdS4CFT3.Scalar.Thermal.Polar.Frequency in
theorem incoming_trajectory_analytic {a r σ K c:ℝ} (ha:0≤a) (hot:a<3)
    (R:0<r) (R1:r≤1) (sp:0<σ) (Rc:r<frobRadius a K c) (H:ℂ) {s:ℂ}
    (S:s∈incomingOpenHalfStrip a) (I:IsUnit (1-rnJointOperator a r σ ha hot R R1 sp (K,c,s))):
    AnalyticAt ℂ (fun z=>rnJointTrajectory a r σ ha hot R R1 sp H (K,c,z)) s:=by
  let T:=fun z=>rnJointOperator a r σ ha hot R R1 sp (K,c,z)
  let g:=fun z=>rnJointForce a r σ H (K,c,z)
  have TA:AnalyticAt ℂ T s:=integralTeam_analytic R1 sp (rnExterior_action_entire a K c r ha hot R s)
  have GA:AnalyticAt ℂ g s:=((freeState σ).analyticAt _).comp (incoming_seed_analytic hot R Rc S)
  exact ((restored σ).analyticAt _).comp (analytic_selected TA GA I)

namespace CrossingChart
variable {a:ℝ} {ha:0≤a} {hot:a<3}

def incomingDomain (A:CrossingChart a ha hot) (K c:ℝ):Set ℂ :=
  {s | A.r<frobRadius a K c ∧ s∈incomingOpenHalfStrip a ∧ ‖A.op (K,c,s)‖<1}

theorem incoming_regular (A:CrossingChart a ha hot) {K c:ℝ} {s:ℂ}
    (P:s∈A.incomingDomain K c):
    RegularEF a K c s (A.Y (K,c,s)) (A.D (K,c,s))∧A.Y (K,c,s) 1=1∧
      A.Y (K,c,s) 0=A.source (K,c,s)∧canonical s (A.Y (K,c,s)) (A.D (K,c,s))=A.canon (K,c,s):=by
  let p:FrobParameter:=(K,c,s)
  have I:IsUnit (1-A.op p):=IsUnit.one_sub_of_norm_lt_one (x:=A.op p) P.2.2
  have T:=rnJointTrajectory_actual ha hot A.rpos A.rlt.le A.σpos 1 p I
  have B:=incoming_reflected_glued_RN ha hot A.rpos A.rlt P.1 P.2.1 T
  have Y0:A.Y p 0=extField A.rlt.le (A.traj p) 1:=B.2.2.1
  have D0:A.D p 0= -extSlope A.rlt.le (A.traj p) 1:=B.2.2.2
  refine ⟨B.1,B.2.1,?_,?_⟩
  · change A.Y p 0=A.source p
    rw [Y0]
    unfold source rnUVSource extField
    rw [extRad_at _ ⟨A.rlt.le,le_rfl⟩]
  · change canonical s (A.Y p) (A.D p)=A.canon p
    unfold canon canonical rnUVCanonical
    rw [Y0,D0]
    unfold extSlope extField rnUVSource
    rw [extRad_at _ ⟨A.rlt.le,le_rfl⟩]

theorem incoming_readouts_analytic (A:CrossingChart a ha hot) {K c:ℝ} {s:ℂ}
    (P:s∈A.incomingDomain K c):
    AnalyticAt ℂ (fun z=>A.source (K,c,z)) s ∧ AnalyticAt ℂ (fun z=>A.canon (K,c,z)) s:=by
  have I:IsUnit (1-A.op (K,c,s)):=IsUnit.one_sub_of_norm_lt_one (x:=A.op (K,c,s)) P.2.2
  have Q:=incoming_trajectory_analytic ha hot A.rpos A.rlt.le A.σpos P.1 1 P.2.1 I
  exact ⟨rnUVSource_analytic A.rlt.le Q,rnUVCanonical_analytic A.rlt.le Q⟩

end CrossingChart

theorem incoming_frequency_chart_center {a K c:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ}
    (S:s∈incomingOpenHalfStrip a):
    s∈(frequencyChart a K c ha hot s).incomingDomain K c:=by
  let A:=frequencyChart a K c ha hot s
  have C:frobGrowth a K c≤A.cap:=by change frobGrowth a K c≤frobGrowth a K c+1;linarith
  have G:=frobGrowth_pos hot K c
  have Q:frobJointRadius A.cap≤frobRadius a K c:=by
    unfold frobJointRadius frobRadius
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left C (by norm_num))
  have Rc:A.r<frobRadius a K c:=A.rcap.trans_le Q
  exact ⟨Rc,S,rnJointOperator_small ha hot A.rpos A.rlt.le A.σpos
    (frequency_chart_matrix_bound (K:=K) (c:=c) ha hot s)⟩

theorem incoming_frequency_neighborhood {a K c:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ}
    (S:s∈incomingOpenHalfStrip a):
    (frequencyChart a K c ha hot s).incomingDomain K c∈𝓝 s:=by
  let A:=frequencyChart a K c ha hot s
  have P:s∈A.incomingDomain K c:=incoming_frequency_chart_center ha hot S
  have OC:Continuous A.op:=rnJointOperator_continuous a A.r A.σ ha hot A.rpos A.rlt.le A.σpos
  have PC:Continuous (fun z:ℂ=>(K,c,z)):=continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have NC:Continuous (fun t:Traj A.r 1→L[ℂ]Traj A.r 1=>‖t‖):=@continuous_norm (Traj A.r 1→L[ℂ]Traj A.r 1) _
  have N:Continuous (fun z:ℂ=>‖A.op (K,c,z)‖):=NC.comp (OC.comp PC)
  filter_upwards [(N.tendsto s).eventually (Iio_mem_nhds P.2.2),
    (incomingOpenHalfStrip_open a).mem_nhds S] with z T H
  exact ⟨P.1,H,T⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

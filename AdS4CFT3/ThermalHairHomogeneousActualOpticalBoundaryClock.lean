import AdS4CFT3.ThermalHairHomogeneousBoundedOpticalClock

/-!
# The true optical time has a finite boundary value with a 1/r rate

The physical speed is asymptotic to r² and the optical clock
is increasing. Its previously checked boundedness implies a
finite limit τInf. The precise primitive comparison with 2/r
gives 0≤τInf−τ(r)≤2/r at sufficiently large r. In particular
the difference multiplied by the physical BF logarithm tends
to zero, which is needed for the actual ingoing EF boundary
source and response to transform by the same finite phase.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem ActualHomogeneousJostData.actual_optical_clock_finite_boundary
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P):
    ∃τInf:ℝ,Tendsto τ atTop (𝓝 τInf)∧∀r>P.R,τ r≤τInf:=by
  obtain ⟨M,H⟩:=actual_optical_clock_upper_bound B J
  let a:=P.R+1
  have ap:P.R<a:=lt_add_one _
  let f:=fun r:ℝ=>τ (max a r)
  have mono:Monotone f:=by
    intro x y xy
    exact J.background.clock_mono (ap.trans_le (le_max_left _ _)) (ap.trans_le (le_max_left _ _))
      (max_le_max_left a xy)
  have bd:BddAbove (range f):=⟨M,by rintro _ ⟨r,rfl⟩;exact H _ (ap.trans_le (le_max_left _ _))⟩
  let τInf:=⨆r:ℝ,f r
  have F:Tendsto f atTop (𝓝 τInf):=tendsto_atTop_ciSup mono bd
  have L:Tendsto τ atTop (𝓝 τInf):=F.congr' (by
    filter_upwards [eventually_ge_atTop a] with r hr
    unfold f
    rw [max_eq_right hr])
  refine ⟨τInf,L,?_⟩
  intro r hr
  apply ge_of_tendsto L
  filter_upwards [eventually_gt_atTop r] with q rq
  exact J.background.clock_mono hr (hr.trans rq) rq.le

theorem ActualHomogeneousJostData.actual_optical_boundary_clock_rate
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {τInf:ℝ} (L:Tendsto τ atTop (𝓝 τInf)):
    ∃a:ℝ,max P.R 1<a∧∀r≥a,0≤τInf-τ r∧τInf-τ r≤2/r:=by
  have S:Tendsto (fun r=>P.s r/r^2) atTop (𝓝 1):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 1
  obtain ⟨a,A⟩:=eventually_atTop.mp ((S.eventually
    (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1))).and (eventually_gt_atTop (max P.R 1)))
  have ap:max P.R 1<a:=(A a le_rfl).2
  have a0:0<a:=zero_lt_one.trans ((le_max_right P.R 1).trans_lt ap)
  have ar:P.R<a:=(le_max_left P.R 1).trans_lt ap
  let f:=fun r:ℝ=>τ r+2/r
  have Jf(r:ℝ)(hr:a≤r):HasDerivAt f ((P.s r)⁻¹-2/r^2) r:=by
    have d:HasDerivAt (fun t:ℝ=>2/t) (-2/r^2) r:=by
      apply ((hasDerivAt_const r (2:ℝ)).div (hasDerivAt_id' r) (a0.trans_le hr).ne').congr_deriv
      ring
    apply ((J.background.clock r (ar.trans_le hr)).fun_add d).congr_deriv
    ring
  have anti:AntitoneOn f (Ici a):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a) (fun r hr=>(Jf r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ici] at hr
      exact (Jf r hr.le).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(Jf r hr.le).deriv,sub_nonpos,←one_div]
      have rp:=a0.trans hr
      have sp:=J.background.positive r (ar.trans hr)
      have E:1/2*r^2<P.s r:=(lt_div_iff₀ (sq_pos_of_pos rp)).mp (A r hr.le).1
      apply (div_le_iff₀ sp).mpr
      have q:1≤2*P.s r/r^2:=(le_div_iff₀ (sq_pos_of_pos rp)).mpr (by linarith)
      convert q using 1 <;> ring
  have T:Tendsto (fun r:ℝ=>2/r) atTop (𝓝 0):=by
    simpa only [two_mul,div_eq_mul_inv,zero_add] using
      (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul 2
  have F:Tendsto f atTop (𝓝 τInf):=by
    simpa only [add_zero] using L.add T
  refine ⟨a,ap,?_⟩
  intro r hr
  have lower:τ r≤τInf:=by
    apply ge_of_tendsto L
    filter_upwards [eventually_gt_atTop r] with q rq
    exact J.background.clock_mono (ar.trans_le hr) (ar.trans_le (hr.trans rq.le)) rq.le
  have upper:τInf≤f r:=by
    apply le_of_tendsto F
    filter_upwards [eventually_gt_atTop r] with q rq
    exact anti hr (hr.trans rq.le) rq.le
  exact ⟨sub_nonneg.mpr lower,(sub_le_iff_le_add).mpr (by simpa [f,add_comm] using upper)⟩

#print axioms ActualHomogeneousJostData.actual_optical_clock_finite_boundary
#print axioms ActualHomogeneousJostData.actual_optical_boundary_clock_rate
end AdS4CFT3.Scalar.Thermal.Homogeneous

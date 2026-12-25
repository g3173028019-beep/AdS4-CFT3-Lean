import AdS4CFT3.ThermalHairPolarDynamicFamilyJointAngularPhysicalEnds
import AdS4CFT3.ThermalHairPolarDynamicPhysicalAngularFamily
import AdS4CFT3.ThermalHairPolarDynamicHarmonicGrowthCounting

/-! # Convert one family inverse-angle cutoff to the actual original positive matrix and spectrum

Uniform high-angle positivity in the true moving-distance
family gives the exact physical S-deformed potential matrix
for each sufficiently large compact harmonic on every nearby
physical areal exterior. The actual original five-field
energy theorem, physical strong BF and metric endpoint
conditions, and real-axis theorem then give a single
high-angular exclusion threshold across the neighborhood.
No separate background-dependent spectral cutoff is inserted.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Filter Set Complex
open scoped Topology

theorem moving_family_angular_positive_actual_matrix
    {X:Type*} [TopologicalSpace X] {b:X} {P:X→PhysicalWeylProblem}
    (B:∀x,WeylBackground (P x))
    (dp:∀ᶠ x in 𝓝 b,∀r>(P x).R,0<(P x).d r)
    {μ κ a L:ℝ} (Lp:0<L)
    (U:∀ᶠ x in 𝓝 b,∀t>0,∀lam>L,
      AngularPositive (movingAngularPhysicalBackground P (x,t)) lam⁻¹
        (movingAngularTheta P μ κ a (x,t)) (movingAngularTau P μ κ a (x,t))):
    ∀ᶠ x in 𝓝 b,∀lam>L,∀r>(P x).R,
      let q:=physicalPath (P x).d (P x).s (P x).Z (P x).p (P x).b (P x).M (P x).g lam r
      let A:=robinReference q r (robinTheta μ κ a r) (robinTau μ κ a r)
      0<A.v11∧0<A.v11*A.v22-A.v12^2:=by
  filter_upwards [U,dp] with x U0 dx
  intro lam hl r hr
  let A:=P x
  let t:=r-A.R
  have tp:0<t:=sub_pos.mpr hr
  have re:movingPhysicalRadius P (x,t)=r:=by unfold movingPhysicalRadius;dsimp [t,A];ring
  have H:=U0 t tp lam hl
  unfold movingAngularPhysicalBackground movingAngularTheta movingAngularTau at H
  rw [re] at H
  have lp:=Lp.trans hl
  have rp:0<r:=(B x).exterior.radius.trans hr
  have fp:0<(physicalBackground A.d A.s A.Z A.p A.b A.M A.g r).F:=(B x).exterior.speed r hr
  have d:0<(physicalBackground A.d A.s A.Z A.p A.b A.M A.g r).d:=dx r hr
  have V:=angular_physical_matrix_positive (physicalBackground A.d A.s A.Z A.p A.b A.M A.g r)
    lam⁻¹ r (robinTheta μ κ a r) (robinTau μ κ a r) (inv_pos.mpr lp) rp d fp (B x).gpos rfl H
  rw [physical_angular_path,inv_inv] at V
  exact V

theorem actual_family_high_angular_no_growth_from_matrix
    {X ι:Type*} [TopologicalSpace X] {b:X}
    (K:CompactHarmonicSpectrum ι) (P:X→PhysicalWeylProblem)
    (B:∀x i,WeylBackground ((P x).withHarmonic (K.eigenvalue i)))
    {μ κ a L:ℝ} (mp:0<μ) (cut:∀r≥a,0<robinEll μ κ r)
    (rad:∀ᶠ x in 𝓝 b,(P x).R<a∧(P x).mu=μ)
    (bgQ:∀x i,Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates (P x).d (P x).s (P x).Z
      (P x).p (P x).b (P x).M (P x).g (K.eigenvalue i) r 4)) atTop (𝓝 0))
    (V:∀ᶠ x in 𝓝 b,∀lam>L,∀r>(P x).R,
      let q:=physicalPath (P x).d (P x).s (P x).Z (P x).p (P x).b (P x).M (P x).g lam r
      let A:=robinReference q r (robinTheta μ κ a r) (robinTau μ κ a r)
      0<A.v11∧0<A.v11*A.v22-A.v12^2):
    ∀ᶠ x in 𝓝 b,∀i, L<K.eigenvalue i→∀z:ℂ,0<z.re→
      ¬RealRobinMode ((P x).withHarmonic (K.eigenvalue i)) κ z:=by
  filter_upwards [rad,V] with x ⟨ra,μeq⟩ matrix
  intro i hi z zr W
  let Q:=(P x).withHarmonic (K.eigenvalue i)
  let C:=B x i
  have zi:z.im=0:=C.full_growth_real zr W
  have e:(z.re:ℂ)=z:=by apply Complex.ext <;> simp [zi]
  rw [←e] at W
  obtain ⟨α,w,M,nonzero⟩:=W
  have mu:Q.mu=μ:=μeq
  have BF:∃β:ℂ,BFPacket (dynBFLog μ) dynBFWeight (realLift Q.s) w β ((κ:ℂ)*β):=by
    refine ⟨α,?_⟩
    rw [←mu]
    exact M.BF
  have zero:=actual_real_robin_no_growth_of_positive_potential C.jets C.geom C.smooth C.gpos C.lampos C.exterior
    C.lapse C.ell C.metricInfinity C.gradientRate (bgQ x i) mp ra cut
    (matrix (K.eigenvalue i) hi) zr M.onShell M.incoming M.metric BF
  obtain ⟨r,hr,h⟩:=nonzero
  exact h (zero r hr)

#print axioms moving_family_angular_positive_actual_matrix
#print axioms actual_family_high_angular_no_growth_from_matrix
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular

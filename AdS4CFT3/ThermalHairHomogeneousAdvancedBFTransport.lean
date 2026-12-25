import AdS4CFT3.ThermalHairHomogeneousActualEFPhaseRate
import AdS4CFT3.ThermalHairHomogeneousEFRegularLapse
import AdS4CFT3.ThermalHairHomogeneousCompletePhysicalSourceSpectrum

/-!
# Exact strong BF readout of the actual regular ingoing coordinate mode

The advanced optical pair is e^{-zτ}(ψ,η). The genuine EF
scalar master is r h, and its corrected radial optical
normal is S (r h)' + z r h. Both are exactly the rephased
static master pair. Since the finite optical boundary
phase has negligible logarithmic drift, the strong BF
source and finite response are multiplied by the same
nonzero scalar e^{-zτInf}. The Dirichlet and fixed-real
Robin source conditions and susceptibilities are unchanged.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem phase_transport_strong_BF {μ:ℝ} {s:ℝ→ℝ}
    {ψ η q:ℝ→ℂ} {α β c:ℂ}
    (BF:HomogeneousBFTrace μ s ψ η α β)
    (Q:Tendsto q atTop (𝓝 c))
    (L:Tendsto (fun r=>dynBFLog μ r*(q r-c)) atTop (𝓝 0)):
    HomogeneousBFTrace μ s (fun r=>q r*ψ r) (fun r=>q r*η r) (c*α) (c*β):=by
  have X(r:ℝ):homogeneousBFValue (fun r=>q r*ψ r) r=q r*homogeneousBFValue ψ r:=by
    unfold homogeneousBFValue
    ring
  have N(r:ℝ):homogeneousBFNormal s (fun r=>q r*ψ r) (fun r=>q r*η r) r=
      q r*homogeneousBFNormal s ψ η r:=by
    unfold homogeneousBFNormal homogeneousBFValue
    ring
  constructor
  · have E:Tendsto (fun r=>q r*(homogeneousBFValue ψ r-dynBFLog μ r*α)+
      dynBFLog μ r*(q r-c)*α) atTop (𝓝 (c*β)):=by
      simpa only [zero_mul,add_zero] using (Q.mul BF.response).add (L.mul_const α)
    apply E.congr'
    filter_upwards with r
    rw [X]
    ring
  · have E:Tendsto (fun r=>q r*(dynBFLog μ r*(homogeneousBFNormal s ψ η r-α))+
      dynBFLog μ r*(q r-c)*α) atTop (𝓝 0):=by
      simpa only [zero_mul,mul_zero,add_zero] using (Q.mul BF.normal).add (L.mul_const α)
    apply E.congr'
    filter_upwards with r
    rw [N]
    ring

def ActualHomogeneousJostData.advancedMaster {P:PhysicalWeylProblem}
    {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ) (z:ℂ) (r:ℝ):ℂ:=
  (r:ℂ)*J.h z r

def ActualHomogeneousJostData.advancedOpticalNormal {P:PhysicalWeylProblem}
    {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ) (z:ℂ) (r:ℝ):ℂ:=
  (P.s r:ℂ)*(J.h z r+(r:ℂ)*deriv (J.h z) r)+z*(r:ℂ)*J.h z r

theorem ActualHomogeneousJostData.actual_advanced_master_phase_readout
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    {z:ℂ} (zp:z∈closedLaplace) {r:ℝ} (hr:P.R<r):
    J.advancedMaster z r=advancedBoundaryPhase z τ r*J.ψ z r∧
      J.advancedOpticalNormal z r=advancedBoundaryPhase z τ r*J.η z r:=by
  have e:Complex.exp (-z*(τ r:ℂ))*Complex.exp (z*(τ r:ℂ))=1:=by
    rw [←Complex.exp_add,show -z*(τ r:ℂ)+z*(τ r:ℂ)=0 by ring,Complex.exp_zero]
  have h: J.h z r=advancedBoundaryPhase z τ r*J.scalar z r:=by
    unfold ActualHomogeneousJostData.scalar Jost.staticField Jost.clockFactor advancedBoundaryPhase
    rw [←mul_assoc,e,one_mul]
  have d:=J.actual_advanced_derivative_rephase zp hr
  constructor
  · unfold ActualHomogeneousJostData.advancedMaster ActualHomogeneousJostData.ψ masterField
    rw [h]
    ring
  · unfold ActualHomogeneousJostData.advancedOpticalNormal ActualHomogeneousJostData.η masterOpticalNormal
    rw [h,d]
    unfold advancedBoundaryPhase scalarMomentum realLift
    field_simp [Complex.ofReal_ne_zero.mpr (J.background.positive r hr).ne',
      Complex.ofReal_ne_zero.mpr (J.background.radius.trans hr).ne'] <;> ring

theorem ActualHomogeneousJostData.actual_advanced_strong_BF_readouts
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {τInf:ℝ} (L:Tendsto τ atTop (𝓝 τInf)) {z:ℂ} (zp:z∈closedLaplace):
    HomogeneousBFTrace P.mu P.s (J.advancedMaster z) (J.advancedOpticalNormal z)
      (Complex.exp (-z*(τInf:ℂ))*J.α z) (Complex.exp (-z*(τInf:ℂ))*J.β z):=by
  obtain ⟨Q,E⟩:=J.actual_advanced_boundary_phase_limits B L z
  have BF:=phase_transport_strong_BF (J.physical_BF B T zp) Q E
  apply homogeneous_BF_trace_exterior_congr BF
  intro r hr
  exact ⟨(J.actual_advanced_master_phase_readout zp hr).1.symm,
    (J.actual_advanced_master_phase_readout zp hr).2.symm⟩

theorem advanced_BF_source_and_response_ratios_invariant {c α β:ℂ} (cn:c≠0) (κ:ℝ):
    (c*β)/(c*α)=β/α∧
    ((κ:ℂ)*(c*α)-c*β)=c*((κ:ℂ)*α-β)∧
    (c*α)/((κ:ℂ)*(c*α)-c*β)=α/((κ:ℂ)*α-β):=by
  have e:((κ:ℂ)*(c*α)-c*β)=c*((κ:ℂ)*α-β):=by ring
  exact ⟨mul_div_mul_left _ _ cn,e,by rw [e,mul_div_mul_left _ _ cn]⟩

#print axioms phase_transport_strong_BF
#print axioms ActualHomogeneousJostData.actual_advanced_strong_BF_readouts
end AdS4CFT3.Scalar.Thermal.Homogeneous

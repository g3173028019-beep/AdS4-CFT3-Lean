import AdS4CFT3.ThermalHairHomogeneousTortoiseMaster
import AdS4CFT3.ThermalHairPolarDynamicTrueHorizonKGFromCompactTip

/-!
# Actual homogeneous effective potential on the same true finite-haired geometry

Unlike the positive compact angular two-component chart, the homogeneous
master potential has no angular denominator. Use the existing actual
compactified coordinates F=S/r², P=r² phi', Q=r V', rho=r⁻²,
E=rZ-2S. The exact derivative of the backreaction weight is
-(3F+E rho)P²+2d Q P+gamma F rho P⁴. Substitution into the true
optical homogeneous master yields a compact polynomial potential ratio
and a finite horizon limit. The asymptotic BF coefficient -1/4 is
computed directly on the actual background, not assumed as a probe
boundary equation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_homogeneous_background (B:WeylBackground P):
    BackgroundJets P.R P.g (realLift P.d) (realLift P.s) (realLift P.p) (realLift P.b):=by
  refine ⟨B.geom.radius,fun r hr=>Complex.ofReal_ne_zero.mpr (B.lapse r hr),
    B.geom.nonzeroSpeed,?_ ,fun r hr=>(B.geom.speed r hr).differentiableAt,
    fun r hr=>(B.geom.gradient r hr).differentiableAt,B.jets.background.scalar⟩
  intro r hr
  apply (B.geom.lapse r hr).congr_deriv
  unfold lapseJet
  ring

def compactBackreactionSlope (q:Data):ℝ:=
  -(3*q.F+E q*q.rho)*q.P^2+2*q.d*q.Q*q.P+q.gamma*q.F*q.rho*q.P^4

def compactHomogeneousRatio (q:Data):ℝ:=
  2*q.F+E q*q.rho+q.d*q.mass-q.gamma*q.F*q.rho*q.P^2+
    2*q.gamma*q.rho*compactBackreactionSlope q

def actualHomogeneousPotential (P:PhysicalWeylProblem) (r:ℝ):ℝ:=
  P.s r*compactHomogeneousRatio (physicalPath P.d P.s P.Z P.p P.b P.M P.g P.lam r)

theorem actual_backreaction_weight_derivative (B:WeylBackground P) {r:ℝ} (hr:P.R<r):
    HasDerivAt (backreaction (realLift P.s) (realLift P.p))
      (compactBackreactionSlope (physicalPath P.d P.s P.Z P.p P.b P.M P.g P.lam r):ℂ) r:=by
  have I:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (B.geom.radius.trans hr).ne'
  have sn:(P.s r:ℂ)≠0:=B.geom.nonzeroSpeed r hr
  apply (((I.fun_pow 3).fun_mul (B.geom.speed r hr)).fun_mul ((B.geom.gradient r hr).fun_pow 2)).congr_deriv
  unfold compactBackreactionSlope physicalPath physicalData E ellR speedJet scalarGradientJet realLift
  push_cast
  field_simp [rn,sn] <;> ring

theorem actual_homogeneous_potential_readout (B:WeylBackground P) {r:ℝ} (hr:P.R<r):
    effectivePotential P.g (realLift P.d) (realLift P.s) (realLift P.p) (realLift P.M) r=
      (actualHomogeneousPotential P r:ℂ):=by
  rw [effectivePotential,(B.geom.speed r hr).deriv,(actual_backreaction_weight_derivative B hr).deriv]
  unfold actualHomogeneousPotential compactHomogeneousRatio physicalPath physicalData E ellR speedJet realLift
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (B.geom.radius.trans hr).ne'] <;> ring

theorem compact_homogeneous_ratio_continuous (g l:ℝ):
    Continuous (fun x:Coordinates=>compactHomogeneousRatio (fromCoordinates g l x)):=by
  unfold compactHomogeneousRatio compactBackreactionSlope E fromCoordinates
  fun_prop

theorem actual_homogeneous_potential_tip (P:PhysicalWeylProblem)
    {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (B:WeylBackground P):
    Tendsto (actualHomogeneousPotential P) (𝓝[>]P.R) (𝓝 0):=by
  obtain ⟨x,L,_,_,_⟩:=B.exterior.tip
  obtain ⟨sl,_⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T B.geom
  have ratio:=((compact_homogeneous_ratio_continuous P.g P.lam).tendsto x).comp L
  have E:Tendsto (fun r=>P.s r*compactHomogeneousRatio
      (fromCoordinates P.g P.lam (physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r)))
      (𝓝[>]P.R) (𝓝 0):=by simpa only [Function.comp_def,zero_mul] using sl.mul ratio
  apply E.congr'
  filter_upwards with r
  rw [physical_normalized_data]
  rfl

theorem compact_homogeneous_ratio_UV (g l:ℝ):
    compactHomogeneousRatio (fromCoordinates g l (uvOrigin l))= -(1/4):=by
  simp [compactHomogeneousRatio,compactBackreactionSlope,fromCoordinates,uvOrigin,E]
  ring

theorem actual_homogeneous_BF_optical_coefficient (P:PhysicalWeylProblem) (B:WeylBackground P):
    Tendsto (fun r=>actualHomogeneousPotential P r/r^2) atTop (𝓝 (-(1/4))) :=by
  have V:=((compact_homogeneous_ratio_continuous P.g P.lam).tendsto
      (uvOrigin P.lam)).comp B.exterior.uv
  rw [compact_homogeneous_ratio_UV] at V
  have S:Tendsto (fun r=>P.s r/r^2) atTop (𝓝 1):=by
    simpa [physicalCoordinates,physicalPath,physicalData,toCoordinates,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 1
  have K:Tendsto (fun r=>P.s r/r^2*compactHomogeneousRatio
      (fromCoordinates P.g P.lam (physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r)))
      atTop (𝓝 (-(1/4))):=by simpa only [Function.comp_def,one_mul] using S.mul V
  apply K.congr'
  filter_upwards with r
  rw [physical_normalized_data]
  unfold actualHomogeneousPotential
  ring

/-- Exact finite-hair correction of the simple inverse-square BF
S-deformation, after removing the critical UV r² coefficient. -/
def compactHomogeneousDeformedRatio (q:Data):ℝ:=
  (9/4)*(q.F-q.d)+q.d*(q.mass+9/4)+q.rho*
    ((3/2)*E q-(3/2)*q.gamma*q.F*q.P^2+2*q.gamma*compactBackreactionSlope q)

def actualHomogeneousDeformedPotential (P:PhysicalWeylProblem) (r:ℝ):ℝ:=
  P.s r*compactHomogeneousDeformedRatio (physicalPath P.d P.s P.Z P.p P.b P.M P.g P.lam r)

theorem actual_homogeneous_BF_deformation (B:WeylBackground P) {r:ℝ} (hr:P.R<r):
    (actualHomogeneousDeformedPotential P r:ℂ)=
      (actualHomogeneousPotential P r:ℂ)+
        (realLift P.s r*deriv (realLift P.s) r)/(2*(r:ℂ))-
        3*(realLift P.s r)^2/(4*(r:ℂ)^2):=by
  rw [(B.geom.speed r hr).deriv]
  unfold actualHomogeneousDeformedPotential actualHomogeneousPotential compactHomogeneousDeformedRatio
    compactHomogeneousRatio physicalPath physicalData E ellR speedJet realLift
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (B.geom.radius.trans hr).ne'] <;> ring

#print axioms actual_homogeneous_background
#print axioms actual_homogeneous_potential_readout
#print axioms actual_homogeneous_BF_optical_coefficient
#print axioms actual_homogeneous_BF_deformation
end AdS4CFT3.Scalar.Thermal.Homogeneous

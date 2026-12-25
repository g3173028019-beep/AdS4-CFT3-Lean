import AdS4CFT3.ThermalHairPolarDynamicActualSeedPhysicalRows
import AdS4CFT3.ThermalHairPolarStaticAdvancedReduction

/-! # Actual canonical zero-frequency seed supplies the undivided original static rows

A canonical SeedODE with z=0 already contains the
literal regular advanced equations. Evaluate the true
metric and matter coefficients and use the physical
background KG identity. The six regular equations
then give precisely the archived StaticCore regular
rows: two primitive derivatives, shift/Klein–Gordon
radial derivatives, and the two undivided Einstein
constraints. No singular z-dependent offSlope
expression is evaluated or assumed at zero frequency.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex Frequency FiniteTransfer UVScale
open scoped Topology

def zeroSeedAdvanced (a:Advanced):StaticCore.Advanced:=
  ⟨a.size,a.matter,a.shift,a.normal,a.lapse,a.volumeJet⟩

set_option maxHeartbeats 500000 in
theorem actual_canonical_zero_seed_regular_rows
    {R t k d₀ p₀ p₁ l₀ B₀ U₀ g l:ℝ} {d s Z p b M:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p b M)
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b) (realLift M) g)
    (H:HorizonMetric R t k d s) {C V:ℂ} {P:Seed R t}
    (S:SeedODE H.interval (canonicalSlab T H) d s k g l 0 C V P):
    let u:=fun r:ℝ=>zeroSeedAdvanced (advancedAt P (projIcc R t H.interval.le r))
    ∀r∈Ioo R t,StaticCore.RegularRows r (d r) (s r) (Z r) (p r) (b r) (M r)
      ((deriv s r:ℝ):ℂ) (((deriv d r:ℝ):ℂ)/(d r:ℂ)) g l u:=by
  let a:=fun r:ℝ=>advancedAt P (projIcc R t H.interval.le r)
  let u:=fun r:ℝ=>zeroSeedAdvanced (a r)
  let F:=canonicalSlab T H
  change ∀r∈Ioo R t,StaticCore.RegularRows r (d r) (s r) (Z r) (p r) (b r) (M r) ((deriv s r:ℝ):ℂ) (((deriv d r:ℝ):ℂ)/(d r:ℂ)) g l u
  intro r er
  let x:Domain R t:=⟨r,Ioo_subset_Icc_self er⟩
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (T.radius.trans er.1).ne'
  have aeq:a r=advancedAt P x:=by
    dsimp [a,x];rw [projIcc_of_mem _ (Ioo_subset_Icc_self er)]
  obtain ⟨R0,I,D,S0,Z0,P0,B,M0,J0⟩:=true_exterior_coefficients T H x er.1
  have red:=real_redshift_from_constraint_geometry G er.1 (T.lapse r er.1).ne'
  have ZZ:F.redshift x=(Z r:ℂ):=by
    change F.redshift x=(Z r:ℂ)
    rw [show F.redshift x=((deriv s r+s r*(deriv d r/d r):ℝ):ℂ) from Z0,←red]
  have mix:=actual_seed_metric_mix_from_background G er.1 (T.lapse r er.1).ne' (T.speed r er.1).ne'
  have J1:F.metricMix x=(r:ℂ)^2*((p r:ℂ)*(Z r:ℂ)-(d r:ℂ)*(b r:ℂ))/(s r:ℂ):=by
    change F.metricMix x=_
    rw [show F.metricMix x=((r^2*p r*(deriv d r/d r)-r^2*deriv p r-2*r*p r:ℝ):ℂ) from J0,mix]
    push_cast <;> rfl
  obtain ⟨m,h⟩:=evaluated_seed_advanced_rows S x I D S0 ZZ P0 B rn
  change advancedMixedResidual r (d r) (s r) (Z r) (p r) g l 0 (advancedAt P x)=0 at m
  change advancedHamiltonianResidual r (d r) (s r) (Z r) (p r) (b r) g l 0 (advancedAt P x)=0 at h
  have cj:HasDerivAt (fun t=>(u t).size) (u r).volume r:=S.areaPrimitive.2 r er
  have vj:HasDerivAt (fun t=>(u t).matter) (u r).normal r:=S.scalarPrimitive.2 r er
  obtain ⟨dy,dyj,Y⟩:=S.longitudinalShift.exterior r er
  obtain ⟨dv,dvj,Q⟩:=S.kleinGordon.exterior r er
  change (s r:ℂ)*dy+(2*((deriv s r:ℝ):ℂ)+(s r:ℂ)*((deriv d r:ℝ):ℂ)/(d r:ℂ)+0*2)*P.shift x=
    -2*P.areaNormal x-4*g*F.profile x*P.scalar x at Y
  change (r:ℂ)^2*(s r:ℂ)*dv+(2*(r:ℂ)*(s r:ℂ)+(r:ℂ)^2*((deriv s r:ℝ):ℂ)+0*(2*((r:ℂ)^2)))*P.scalarNormal x=
    (F.lapse x*(l+F.radius x^2*F.mass x)+4*g*F.radius x^2*F.speed x*F.profile x^2-2*0*F.radius x)*P.scalar x-F.metricMix x*P.metric x at Q
  rw [P0] at Y
  rw [D,S0,P0,M0,R0,J1] at Q
  refine ⟨cj,vj,⟨dy,dyj,?_⟩,⟨dv,dvj,?_⟩,?_,?_⟩
  · dsimp [u,zeroSeedAdvanced];rw [aeq];dsimp [advancedAt];linear_combination (norm:=ring) Y
  · dsimp [u,zeroSeedAdvanced];rw [aeq];dsimp [advancedAt];linear_combination (norm:=ring) Q
  · dsimp [u,zeroSeedAdvanced,StaticCore.mixedRow];rw [aeq]
    dsimp [advancedMixedResidual] at m
    linear_combination (norm:=field_simp [rn] <;> ring) (2*(r:ℂ)^2)*m
  · dsimp [u,zeroSeedAdvanced,StaticCore.areaRow];rw [aeq]
    dsimp [advancedHamiltonianResidual] at h
    linear_combination (norm:=field_simp [rn] <;> ring) (2*(r:ℂ)^2)*h

#print axioms actual_canonical_zero_seed_regular_rows
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency

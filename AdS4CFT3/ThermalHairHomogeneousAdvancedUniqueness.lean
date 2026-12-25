import AdS4CFT3.ThermalHairHomogeneousAdvancedLocalProportional

/-! Focused continuation of the exact homogeneous physical proof. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_homogeneous_regular_advanced_uniqueness {P:PhysicalWeylProblem}
    (B:WeylBackground P)
    {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {τ:ℝ→ℝ} (clock:∀r>P.R,HasDerivAt τ (1/P.s r) r)
    {z:ℂ} (zp:0≤z.re) {ψ η φ χ b c a d:ℝ→ℂ} {bH cH dH:ℂ}
    (F:OpticalMasterRows P.R P.g z (realLift P.d) (realLift P.s) (realLift P.p) (realLift P.M) ψ η)
    (G:OpticalMasterRows P.R P.g z (realLift P.d) (realLift P.s) (realLift P.p) (realLift P.M) φ χ)
    (A:HomogeneousAdvancedTrace P.R P.s τ z ψ η b c bH cH)
    (D:HomogeneousAdvancedTrace P.R P.s τ z φ χ a d P.R dH):
    ∀r>P.R,ψ r=(bH/(P.R:ℂ))*φ r∧η r=(bH/(P.R:ℂ))*χ r:=by
  have rows:=actual_homogeneous_real_optical_rows B F
  have ref:=actual_homogeneous_real_optical_rows B G
  obtain ⟨sl,_⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T B.geom
  have opt:=true_nonextremal_optical_clock_atBot T.gravity T.speed T.speedRatio clock
  obtain ⟨a,ra,near⟩:=homogeneous_regular_advanced_proportional_near_tip rows ref
    (fun r hr=>(T.speed r hr).ne') A D (Complex.ofReal_ne_zero.mpr T.radius.ne') sl opt zp
  let κ:=bH/(P.R:ℂ)
  let Δψ:=fun r=>ψ r-κ*φ r
  let Δη:=fun r=>η r-κ*χ r
  have dif:RealOpticalMasterRows P.R z P.s (actualHomogeneousPotential P) Δψ Δη:=by
    constructor
    · intro r hr
      apply ((rows.field r hr).sub ((ref.field r hr).const_mul κ)).congr_deriv
      unfold Δη
      ring
    · intro r hr
      apply ((rows.normal r hr).sub ((ref.normal r hr).const_mul κ)).congr_deriv
      unfold Δψ
      ring
  obtain ⟨q,hq⟩:=exists_between ra
  have zero:Δψ q=0∧Δη q=0:=⟨sub_eq_zero.mpr (near q hq).1,sub_eq_zero.mpr (near q hq).2⟩
  have all:=real_optical_zero_initial_unique hq.1 dif T.speed (fun r hr=>(T.speedCont r hr).continuousWithinAt)
    (actual_homogeneous_potential_continuous B) zero
  intro r hr
  exact ⟨sub_eq_zero.mp (all r hr).1,sub_eq_zero.mp (all r hr).2⟩

#print axioms actual_homogeneous_regular_advanced_uniqueness
end AdS4CFT3.Scalar.Thermal.Homogeneous

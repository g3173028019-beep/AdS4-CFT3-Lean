import AdS4CFT3.ThermalHairPolarUVAllStressReadouts

/-!
# Horizon-to-boundary longitudinal stress on the original ordered thermal branch

For each of the two independent complex horizon drives and their superpositions,
this returns one genuine exterior Einstein–KG solution, one common radial gauge,
the strong scalar logarithmic trace and all four canonical tensor projections.
The undivided energy statement is valid on the closed right half-plane; extraction
of the energy from this time constraint requires a nonzero frequency.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter Real Polar Polar.UV Polar.Ingoing Polar.Hamilton
open scoped Topology

theorem actual_ordered_longitudinal_all_stress (μ g γ : ℝ) (μp : 0<μ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let F:=qThermalHessianF g γ a
    let S:=qArealSpeed D F;let φ:=qThermalHessianPhi g γ a;let τ:=qArealTortoise R D F
    let B:=qBFBeta R μ a ((qTY g γ a).1)
    ∀ (lam : ℝ) (z : ℂ),0<lam → 0≤z.re → ∀ C V : ℂ,
      ∃ (w : ℝ→Vec) (m h α β : ℂ) (ξ t L : ℝ→ℂ),
        GlobalSeed g γ R lam D S φ τ z C V w ∧ CutoffResponse R lam D S φ z w m h α β ∧
        let j:=limUnder atTop (terminalMomentum D S z w)
        let J:= -(j+z*h)/2;let σ:=h/2
        StressLimits γ μ lam D S φ z m σ J (pressureLimit γ lam z σ J B α)
          (weightedEnergyLimit γ lam z m J (enthalpyValue D S) B α) α (β+(log μ:ℂ)*α)
          (fun r=>w r 0) (fun r=>w r 2) (fun r=>w r 3) ξ t L := by
  filter_upwards [actual_ordered_longitudinal_stress_from_horizon g γ,actual_ordered_polar_background g γ,
    actual_ordered_polar_UV_rates g γ,actual_ordered_positive_redshift g γ,qThermal_path g γ] with a T A F Z path
  let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let N:=qThermalHessianF g γ a;let S:=qArealSpeed D N
  have O:Tendsto (fun r : ℝ=>S r/D r-r^2) atTop (𝓝 (-1)):=by
    apply F.1.congr'
    filter_upwards [eventually_gt_atTop R] with r er
    have nz:D r≠0:=(A.lapse r er).ne'
    change N r-r^2=D r*N r/D r-r^2
    field_simp [nz]
  have B:=qRaw_pull_BF path.1.radius μp a ((qTY g γ a).1)
  dsimp only;intro lam z lp hz C V
  obtain ⟨w,m,h,α,β,W,M⟩:=T lam z lp hz C V
  obtain ⟨ξ,t,L,K⟩:=all_stress_limits A F.2 (fun r e=>(Z r e).2) O
    (fun r e=>path.2.self_of_nhds.scalar r e) (fun r e=>path.2.self_of_nhds.scalar₂ r e) μp B W.radial W.full M
  exact ⟨w,m,h,α,β,ξ,t,L,W,M,K⟩

#print axioms actual_ordered_longitudinal_all_stress
end AdS4CFT3.Scalar.Thermal


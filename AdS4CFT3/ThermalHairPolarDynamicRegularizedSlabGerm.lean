import AdS4CFT3.ThermalHairPolarDynamicRegularizedStaticOperator
import AdS4CFT3.ThermalHairPolarDynamicAnalyticCenterRegularization
import AdS4CFT3.ThermalHairPolarFiniteIdentification

/-!
# Actual holomorphic ordinary exterior transfer of the frequency-regularized equation

The time-independent finite-slab coefficient operator is
the genuine five-field polynomial q=z² velocity. The
archived finite Volterra transfer theorem applies to
this Banach-valued analytic coefficient, including at
the zero frequency. A raw holomorphic center sample
with its genuine static shift zero has an analytic
regularized center; this propagates through every
ordinary compact exterior slab. No horizon or UV
limit is substituted for this radial transfer.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex UVScale FiniteTransfer
open scoped Topology

theorem ordinary_slab_times_analytic {R g l a b:ℝ} {d s Z p b₀ M:ℝ→ℝ}
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b₀ M g l)) (ra:R<a) (z₀:ℂ):
    AnalyticAt ℂ (fun z:ℂ=>times (ordinarySlabCoefficient (b:=b) H ra (z^2))) z₀:=by
  let A:=ordinarySlabCoefficient (b:=b) H ra 0
  let B:=ordinarySlabCoefficient (b:=b) H ra 1-A
  have E:(fun z:ℂ=>times (ordinarySlabCoefficient (b:=b) H ra (z^2)))=
    (fun z:ℂ=>times A+z^2•times B):=by
    funext z
    have e:ordinarySlabCoefficient (b:=b) H ra (z^2)=A+z^2•B:=by
      apply ContinuousMap.ext
      intro r
      exact regular_velocity_CLM_affine _ _ _ _ _ _ _ _ _ _
    rw [e]
    exact (multiplyMatrixLinear (a:=a) (b:=b)).map_add A (z^2•B) |>.trans (by rw [map_smul];rfl)
  rw [E]
  have Q:AnalyticAt ℂ (fun z:ℂ=>z^2) z₀:=analyticAt_id.pow 2
  exact analyticAt_const.add (Q.smul analyticAt_const)

theorem physical_regularized_slab_germ {R g l a b:ℝ} {d s Z p b₀ M:ℝ→ℝ}
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b₀ M g l)) (ra:R<a) (ab:a≤b)
    {z₀:ℂ} {v:ℂ→Cell} (A:AnalyticAt ℂ v z₀):
    ∃W:ℂ→Traj a b,AnalyticAt ℂ W z₀ ∧
      ∀ᶠ z in 𝓝 z₀,
        W z ⟨a,⟨le_rfl,ab⟩⟩=v z ∧
        ∀r∈Ioo a b,HasDerivAt (extRad ab (W z))
          (regularVelocity r (d r) (s r) (Z r) (p r) (b₀ r) (M r) g l (z^2)
            (extRad ab (W z) r)) r:=by
  obtain ⟨W,WA,Q⟩:=finite_exterior_germ ab (ordinary_slab_times_analytic (b:=b) H ra z₀) A
  refine ⟨W,WA,?_⟩
  filter_upwards [Q] with z J
  refine ⟨J.1,?_⟩
  intro r hr
  have h:=J.2 r hr
  rw [extRad_at (W z) (Ioo_subset_Icc_self hr)]
  change HasDerivAt (extRad ab (W z))
    (regularVelocityCLM r (d r) (s r) (Z r) (p r) (b₀ r) (M r) g l (z^2)
      (W z ⟨r,Ioo_subset_Icc_self hr⟩)) r at h
  rwa [regularVelocityCLM_apply] at h

theorem raw_static_center_analytic_slab_germ {R g l a b:ℝ} {d s Z p b₀ M:ℝ→ℝ}
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b₀ M g l)) (ra:R<a) (ab:a≤b)
    {v:ℂ→Cell} (A:AnalyticAt ℂ v 0) (zero:v 0 1=0):
    ∃W:ℂ→Traj a b,AnalyticAt ℂ W 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ),
        scaleShift z (W z ⟨a,⟨le_rfl,ab⟩⟩)=v z ∧
        ∀r∈Ioo a b,HasDerivAt (extRad ab (W z))
          (regularVelocity r (d r) (s r) (Z r) (p r) (b₀ r) (M r) g l (z^2)
            (extRad ab (W z) r)) r:=by
  obtain ⟨W,WA,J⟩:=physical_regularized_slab_germ H ra ab (regularized_center_analytic A)
  refine ⟨W,WA,?_⟩
  filter_upwards [J] with z j
  exact ⟨by rw [j.1,regularized_center_recovers_raw zero],j.2⟩

#print axioms raw_static_center_analytic_slab_germ
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency

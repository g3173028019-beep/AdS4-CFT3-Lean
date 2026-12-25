import AdS4CFT3.ThermalHairHomogeneousLegacyRadialQuarticSecondRegularity

/-! # A single true radial quartic background can reuse the complete original physical construction

The proven C² radial fields permit a constant-in-parameter embedding
into the existing nonlinear family interface. This is merely a
mathematical device for constructing the canonical perturbation
problem of one genuine saddle; it imposes no differentiability of a
nonconstant physical branch. The original mass, lapse and divergence
KG equations hold identically in the dummy parameter. The dummy
tangent is not used to infer the actual nontrivial branch derivative.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open scoped Topology ContDiff

def radialConstantFamily (f:ℝ→ℝ):QBFArealChart→ℝ:=f ∘ Prod.snd

theorem radialConstantFamily_smooth {R:ℝ} {f:ℝ→ℝ} (C:ContDiffOn ℝ 2 f (Ioi R))
    (t:ℝ) {r:ℝ} (hr:R<r):
    ContDiffAt ℝ 2 (radialConstantFamily f) (t,r):=
  (C.contDiffAt (Ioi_mem_nhds hr)).comp (t,r) contDiffAt_snd

theorem radialConstantFamily_partial {f:ℝ→ℝ} {t r:ℝ}
    (D:DifferentiableAt ℝ f r):
    qBFRadPartial (radialConstantFamily f) t r=deriv f r:=by
  have Q:DifferentiableAt ℝ (radialConstantFamily f) (t,r):=
    D.comp _ differentiableAt_snd
  exact (qBFrad_slice_jet Q).deriv.symm

namespace LegacyRadialQuarticEquilibrium
variable {R γ h:ℝ} {m χ φ:ℝ→ℝ} (A:LegacyRadialQuarticEquilibrium R γ h m χ φ)
include A

theorem constant_family_equilibrium (t:ℝ):
    QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h)
      (radialConstantFamily m) (radialConstantFamily χ) (radialConstantFamily φ)
      (radialConstantFamily (legacyRadialMomentum m χ φ)):=by
  obtain ⟨M,C,V,P⟩:=A.radial_fields_C2
  refine ⟨A.radius,fun r hr=>radialConstantFamily_smooth M t hr,
    fun r hr=>radialConstantFamily_smooth C t hr,fun r hr=>radialConstantFamily_smooth V t hr,
    fun r hr=>radialConstantFamily_smooth P t hr,
    fun r _=>qBFPotential_to_force h (φ r),fun r _=>qBFForce_to_curvature h (φ r),?_,?_,?_,?_⟩
  · intro r hr
    refine Eventually.of_forall fun s=>?_
    rw [radialConstantFamily_partial (A.mass r hr).differentiableAt,
      radialConstantFamily_partial (A.scalar r hr)]
    exact (A.mass r hr).deriv
  · intro r hr
    refine Eventually.of_forall fun s=>?_
    rw [radialConstantFamily_partial (A.lapse r hr).differentiableAt,
      radialConstantFamily_partial (A.scalar r hr)]
    exact (A.lapse r hr).deriv
  · intro r hr
    refine Eventually.of_forall fun s=>?_
    rw [radialConstantFamily_partial (A.scalar r hr)]
    rfl
  · intro r hr
    refine Eventually.of_forall fun s=>?_
    rw [radialConstantFamily_partial (A.kg r hr).differentiableAt]
    exact (A.kg r hr).deriv

end LegacyRadialQuarticEquilibrium

#print axioms LegacyRadialQuarticEquilibrium.constant_family_equilibrium
end AdS4CFT3.Scalar.Thermal.Homogeneous

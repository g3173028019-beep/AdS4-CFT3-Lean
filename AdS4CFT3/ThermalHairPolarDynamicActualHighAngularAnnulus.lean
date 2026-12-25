import AdS4CFT3.ThermalHairPolarDynamicHighAngularCompact
import AdS4CFT3.ThermalHairPolarDynamicActualCompactReference
import AdS4CFT3.ThermalHairPolarDynamicPhysicalUVRates
import AdS4CFT3.ThermalHairPolarDynamicRobinGlobalPotential

/-!
# Actual compact hyperbolic physical high-angular annulus

The true radial background d,s,Z,p,b,M does not change as
the scalar harmonic eigenvalue changes. Its normalized
coordinate chart at any fixed reference harmonic can
therefore be used to prove uniform high-angle positivity
on every fixed compact subannulus of the exterior.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Set Filter Complex
open scoped Topology

def fromFixedCoordinates (g l:ℝ) (x:Coordinates):Background:=
  ⟨x 0,x 1,x 2-l*x 0,x 3,x 4,x 5,g,x 6⟩

def physicalBackground (d s Z p b M:ℝ→ℝ) (g:ℝ) (r:ℝ):Background:=
  ⟨d r,s r/r^2,r*Z r-2*s r,r^2*p r,r*b r,(r⁻¹)^2,g,M r⟩

theorem physical_background_from_fixed (d s Z p b M:ℝ→ℝ) (g l r:ℝ):
    fromFixedCoordinates g l (physicalCoordinates d s Z p b M g l r)=
      physicalBackground d s Z p b M g r:=by
  unfold fromFixedCoordinates physicalCoordinates physicalBackground physicalPath physicalData toCoordinates
  congr 1
  unfold ellR
  change r*Z r-2*s r+l*d r-l*d r=r*Z r-2*s r
  ring

theorem physical_angular_path (d s Z p b M:ℝ→ℝ) (g r n:ℝ):
    data (physicalBackground d s Z p b M g r) n=physicalPath d s Z p b M g n⁻¹ r:=by
  unfold data physicalBackground physicalPath physicalData ellR
  congr 1
  ring

theorem continuous_background_from_coordinates {X:Type*} [TopologicalSpace X]
    {x:X → Coordinates} (C:Continuous x) (g l:ℝ):
    ContinuousBackground (fun r=>fromFixedCoordinates g l (x r)):=by
  constructor
  · exact (continuous_apply 0).comp C
  · exact (continuous_apply 1).comp C
  · exact ((continuous_apply 2).comp C).sub (((continuous_apply 0).comp C).const_mul l)
  · exact (continuous_apply 3).comp C
  · exact (continuous_apply 4).comp C
  · exact (continuous_apply 5).comp C
  · exact continuous_const
  · exact (continuous_apply 6).comp C

theorem actual_annulus_angle_cutoff
    {R a c g l:ℝ} {d s Z p b M:ℝ→ℝ} (gp:0<g)
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l))
    (da:∀r>R,0<d r) (ra:R<a) (ac:a≤c)
    {theta tau:ℝ→ℝ} (TC:ContinuousOn theta (Ioi R)) (DC:ContinuousOn tau (Ioi R)):
    ∃ L:ℝ,0<L ∧ ∀lam>L,∀r∈Icc a c,
      let q:=physicalPath d s Z p b M g lam r
      let A:=robinReference q r (theta r) (tau r)
      0<A.v11 ∧ 0<A.v11*A.v22-A.v12^2:=by
  let K:=Icc a c
  letI : CompactSpace K:=isCompact_iff_compactSpace.mp isCompact_Icc
  let B:K→Background:=fun r=>physicalBackground d s Z p b M g r
  let x:K → Coordinates:=fun r=>physicalCoordinates d s Z p b M g l r
  have sub:K⊆Ioi R:=fun r hr=>ra.trans_le hr.1
  have X:Continuous x:=continuousOn_iff_continuous_restrict.mp (H.continuous.mono sub)
  have Q:ContinuousBackground B:=by
    have q:=continuous_background_from_coordinates X g l
    simpa only [x,physical_background_from_fixed,B] using q
  have T:Continuous (fun r:K=>theta r):=continuousOn_iff_continuous_restrict.mp (TC.mono sub)
  have D:Continuous (fun r:K=>tau r):=continuousOn_iff_continuous_restrict.mp (DC.mono sub)
  have bp:∀r:K,0<(B r).d:=fun r=>da r (sub r.property)
  have bf:∀r:K,0<(B r).F:=fun r=>H.speed r (sub r.property)
  have br:∀r:K,0<(B r).rho:=by
    intro r
    change 0<((r:ℝ)⁻¹)^2
    exact sq_pos_of_pos (inv_pos.mpr (H.radius.trans (sub r.property)))
  obtain ⟨eps,ep,P⟩:=angular_positive_uniform Q T D bp bf (fun _=>gp) br
  refine ⟨eps⁻¹,inv_pos.mpr ep,?_⟩
  intro lam hl r hr
  have lp:0<lam:=(inv_pos.mpr ep).trans hl
  have N:|lam⁻¹|<eps:=by
    rw [abs_of_pos (inv_pos.mpr lp)]
    exact (inv_lt_comm₀ lp ep).mpr hl
  let r':K:=⟨r,hr⟩
  have H':=P r' lam⁻¹ N
  have rp:=H.radius.trans (sub hr)
  have positive:=angular_physical_matrix_positive (B r') lam⁻¹ r (theta r) (tau r)
    (inv_pos.mpr lp) rp (bp r') (bf r') gp rfl H'
  rw [show data (B r') lam⁻¹=physicalPath d s Z p b M g lam r by
    dsimp [B,r'];rw [physical_angular_path,inv_inv]] at positive
  exact positive

#print axioms actual_annulus_angle_cutoff
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular

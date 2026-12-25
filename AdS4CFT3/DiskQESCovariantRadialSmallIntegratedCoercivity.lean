import AdS4CFT3.DiskQESCovariantRadialSmallPhysicalPair
import AdS4CFT3.DiskQESCovariantRadialSmallSpatialCoercivity
import AdS4CFT3.DiskQESAngularPhysicalRadialHardy

/-! # Integrated spatial Hessian coercivity at the actual coupled solution

Although the pointwise pure height Hessian is negative, the
small radial solution has a strict lower bound on its actual
spatial second variation over every physical nonradial test
with integrable Hessian. The exact physical radial Hardy
inequality absorbs the height term, leaving at least half of
the full static physical quadratic energy. This is a bona fide
weak stability estimate on the true nonlinear Lorentzian area,
not global height/gradient convexity.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def SmallActualCovariantRadialSolution.spatialHessianDensity {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (ψ : ℝ→ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  covariantNormalSecondVariationDensity x.1 (S.height x.1)
    (radialClosedHeightExtension S.spaceSlope x.1) 0 (radialClosedHeightExtension S.timeSlope x.1) 0
    (ψ x.1 x.2) (graphRadial ψ x.1 x.2) (graphAngular ψ x.1 x.2) 0 0

theorem SmallActualCovariantRadialSolution.spatial_hessian_coercive_point {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (ψ : ℝ→ℝ→ℝ)
    {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    fullQuad (measuredGraphR ψ) (measuredGraphA ψ) x-(1/4)*(measuredGraphHeight ψ x)^2≤
      S.spatialHessianDensity ψ x := by
  have X0:=Ioo_subset_Icc_self X
  have H:|S.height x.1|≤1/16:=by
    unfold SmallActualCovariantRadialSolution.height
    rw [radial_closed_height_extension_eq _ X0]
    exact (radial_small_box_bounds S.pair ⟨x.1,X0⟩).1
  obtain ⟨P,A⟩:=S.actual_slope_bounds ⟨x.1,X0⟩
  have P0:|radialClosedHeightExtension S.spaceSlope x.1|≤x.1^2/8:=by
    rw [radial_closed_height_extension_eq _ X0];exact P
  have A0:|radialClosedHeightExtension S.timeSlope x.1|≤x.1^2/4:=by
    rw [radial_closed_height_extension_eq _ X0];exact A
  have E:=radial_small_spatial_second_variation_lower X H P0 A0
    (ψ x.1 x.2) (graphRadial ψ x.1 x.2) (graphAngular ψ x.1 x.2)
  unfold fullQuad quadratic measuredGraphR measuredGraphA measuredGraphHeight SmallActualCovariantRadialSolution.spatialHessianDensity
  linarith only [E]

theorem SmallActualCovariantRadialSolution.spatial_hessian_coercive_integral {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {ψ : ℝ→ℝ→ℝ} (P : PhysicalFiniteGraph ψ)
    (I : Integrable (S.spatialHessianDensity ψ) diskMeasure):
    (1/2)*graphQuadValue ψ≤∫x,S.spatialHessianDensity ψ x ∂diskMeasure := by
  have J:Integrable (fun x=>(measuredGraphHeight ψ x)^2) diskMeasure:=(physical_graph_height_memLp P).integrable_sq
  have E:=integral_mono_ae (P.finiteQuad.sub (J.const_mul (1/4))) I
    (by filter_upwards [ae_actual_depth] with x X;exact S.spatial_hessian_coercive_point ψ X)
  change (∫x,fullQuad (measuredGraphR ψ) (measuredGraphA ψ) x-(1/4)*(measuredGraphHeight ψ x)^2 ∂diskMeasure)≤
    ∫x,S.spatialHessianDensity ψ x ∂diskMeasure at E
  rw [integral_sub P.finiteQuad (J.const_mul _),integral_const_mul] at E
  have L:=physical_graph_height_l2_jacobi_bound P
  unfold graphQuadValue at L ⊢
  linarith only [E,L]

#print axioms SmallActualCovariantRadialSolution.spatial_hessian_coercive_integral
end AdS4CFT3.DiskQES.Covariant

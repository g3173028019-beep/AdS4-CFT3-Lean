import AdS4CFT3.ThermalHairPolarDynamicAnalyticIncomingSource
import AdS4CFT3.ThermalHairPolarDynamicWeylBandLimits

/-!
# Distinct ordinary real Robin growth modes must be separated by a Dirichlet root

For one actual finite-hair compact harmonic and fixed κ,
two distinct positive real Robin exponents with invertible
Dirichlet source matrices cannot lie on the same
zero-free Dirichlet interval. This includes the closed
interval endpoint issue: the physical response is
continuous at both actual modes with the same κ, whereas
on the intervening Dirichlet-free band it strictly
decreases. A separating genuine Dirichlet determinant
root is therefore necessary (it may be a dark readout).
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

theorem AnalyticIncomingSource.actual_robin_roots_separated_by_dirichlet {P:PhysicalWeylProblem}
    (C:AnalyticIncomingSource P) (B:WeylBackground P) {κ x y:ℝ}
    (xp:0<x) (xy:x<y) (Dx:C.dirichletDet (x:ℂ)≠0) (Dy:C.dirichletDet (y:ℂ)≠0)
    (X:RealRobinMode P κ (x:ℂ)) (Y:RealRobinMode P κ (y:ℂ)):
    ∃a∈Ioo x y,C.dirichletDet (a:ℂ)=0:=by
  have yp:=xp.trans xy
  have ex:C.response (x:ℂ)=(κ:ℂ):=
    (real_robin_mode_iff_weyl B.mupos ((C.dirichlet_free_iff B xp).mpr Dx) (C.response_solved xp Dx)).mp X
  have ey:C.response (y:ℂ)=(κ:ℂ):=
    (real_robin_mode_iff_weyl B.mupos ((C.dirichlet_free_iff B yp).mpr Dy) (C.response_solved yp Dy)).mp Y
  by_contra! free
  let W:=C.actual_weyl_band B xp.le xy free
  let f:=fun r:ℝ=>(C.response (r:ℂ)).re
  have xc:ContinuousAt f x:=Complex.continuous_re.continuousAt.comp
    ((C.response_analyticAt xp Dx).continuousAt.comp Complex.continuous_ofReal.continuousAt)
  have yc:ContinuousAt f y:=Complex.continuous_re.continuousAt.comp
    ((C.response_analyticAt yp Dy).continuousAt.comp Complex.continuous_ofReal.continuousAt)
  have left:Tendsto f (𝓝[>]x) (𝓝 κ):=by
    have E:f x=κ:=by simp only [f,ex,Complex.ofReal_re]
    rw [←E];exact xc.tendsto.mono_left nhdsWithin_le_nhds
  have right:Tendsto f (𝓝[<]y) (𝓝 κ):=by
    have E:f y=κ:=by simp only [f,ey,Complex.ofReal_re]
    rw [←E];exact yc.tendsto.mono_left nhdsWithin_le_nhds
  let t:ℝ:=(x+y)/2
  have T:t∈Ioo x y:=by dsimp [t];constructor <;> linarith
  have H:=strictAnti_band_limit_bounds (W.strict_antitone B) left right T
  exact lt_irrefl κ (H.1.trans H.2)

#print axioms AnalyticIncomingSource.actual_robin_roots_separated_by_dirichlet
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

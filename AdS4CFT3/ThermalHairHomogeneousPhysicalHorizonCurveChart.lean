import AdS4CFT3.ThermalHairHomogeneousActualHorizonSourceInverse

/-! # Actual nonlinear physical horizon curves identify the complete source and state Jacobians

A single equilibrated curve carries its true horizon, intensive,
extensive and Gibbs observables. Two such curves through the same
background with independent horizon tangents identify the genuine
chart derivative and, if the physical static determinant is nonzero,
yield the ordinary local source-state inverse. They need not be
coordinate slices or fixed-ensemble curves. Equalities to the actual
two-control chart hold as nearby germs, not merely at the base point.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

def physicalThermalWork (sα:ℝ×ℝ) (N:ℝ):(ℝ×ℝ)→L[ℝ] ℝ:=
  (-sα.1) • ContinuousLinearMap.fst ℝ ℝ ℝ+
    (-(N*sα.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ

structure PhysicalHorizonResponseCurve (M:RealStaticStateResponse) (p u:ℝ)
    (x sα:ℝ×ℝ) where
  t : ℝ
  horizon : ℝ→ℝ×ℝ
  source : ℝ→ℝ×ℝ
  state : ℝ→ℝ×ℝ
  gibbs : ℝ→ℝ
  tangent : ℝ×ℝ
  horizon_base : horizon t=x
  state_base : state t=sα
  horizon_jet : HasDerivAt horizon tangent t
  source_jet : HasDerivAt source (M.horizonSourceJacobian p u tangent) t
  state_jet : HasDerivAt state (M.horizonStateJacobian p u tangent) t
  gibbs_jet : HasDerivAt gibbs (physicalThermalWork sα M.N (M.horizonSourceJacobian p u tangent)) t

namespace PhysicalHorizonResponseCurve
variable {M:RealStaticStateResponse} {p u:ℝ} {x sα:ℝ×ℝ}

theorem chart_jets_from_independent_curves
    (A B:PhysicalHorizonResponseCurve M p u x sα) {F S:(ℝ×ℝ)→(ℝ×ℝ)}
    (D:DifferentiableAt ℝ F x) (SD:DifferentiableAt ℝ S x)
    (ind:A.tangent.1*B.tangent.2-A.tangent.2*B.tangent.1≠0)
    (AF:∀ᶠ t in 𝓝 A.t,A.source t=F (A.horizon t))
    (BF:∀ᶠ t in 𝓝 B.t,B.source t=F (B.horizon t))
    (AS:∀ᶠ t in 𝓝 A.t,A.state t=S (A.horizon t))
    (BS:∀ᶠ t in 𝓝 B.t,B.state t=S (B.horizon t)):
    HasFDerivAt F (M.horizonSourceJacobian p u) x∧
      HasFDerivAt S (M.horizonStateJacobian p u) x:=by
  exact ⟨genuine_chart_derivative_from_independent_curves D ind
      A.horizon_base B.horizon_base A.horizon_jet B.horizon_jet A.source_jet B.source_jet AF BF,
    genuine_chart_derivative_from_independent_curves SD ind
      A.horizon_base B.horizon_base A.horizon_jet B.horizon_jet A.state_jet B.state_jet AS BS⟩

theorem genuine_thermal_source_inverse_from_independent_curves
    (A B:PhysicalHorizonResponseCurve M p u x sα) {F S:(ℝ×ℝ)→(ℝ×ℝ)}
    (C:ContDiffAt ℝ 1 F x) (SD:DifferentiableAt ℝ S x)
    (ind:A.tangent.1*B.tangent.2-A.tangent.2*B.tangent.1≠0)
    (AF:∀ᶠ t in 𝓝 A.t,A.source t=F (A.horizon t))
    (BF:∀ᶠ t in 𝓝 B.t,B.source t=F (B.horizon t))
    (AS:∀ᶠ t in 𝓝 A.t,A.state t=S (A.horizon t))
    (BS:∀ᶠ t in 𝓝 B.t,B.state t=S (B.horizon t))
    (un:u≠0):
    M.det≠0↔
      ∃g:(ℝ×ℝ)→(ℝ×ℝ),g (F x)=x∧
        (∀ᶠ z in 𝓝 x,g (F z)=z)∧(∀ᶠ y in 𝓝 (F x),F (g y)=y)∧
        DifferentiableAt ℝ g (F x)∧HasFDerivAt (S ∘ g) M.sourceStateJacobian (F x):=by
  obtain ⟨D,E⟩:=A.chart_jets_from_independent_curves B (C.differentiableAt (by norm_num)) SD ind AF BF AS BS
  constructor
  · intro dn
    obtain ⟨g,gx,l,r,gi,si⟩:=M.actual_horizon_source_state_local_inverse un dn C D E
    exact ⟨g,gx,l,r,gi.differentiableAt,si⟩
  · rintro ⟨g,_,l,_,gi,_⟩
    exact M.actual_horizon_chart_invertibility_requires_static_det D gi l

theorem genuine_horizon_gibbs_jet_from_independent_curves
    (A B:PhysicalHorizonResponseCurve M p u x sα)
    {G:(ℝ×ℝ)→ℝ}
    (D:DifferentiableAt ℝ G x)
    (ind:A.tangent.1*B.tangent.2-A.tangent.2*B.tangent.1≠0)
    (AG:∀ᶠ t in 𝓝 A.t,A.gibbs t=G (A.horizon t))
    (BG:∀ᶠ t in 𝓝 B.t,B.gibbs t=G (B.horizon t)):
    HasFDerivAt G ((physicalThermalWork sα M.N).comp (M.horizonSourceJacobian p u)) x:=
  genuine_chart_derivative_from_independent_curves D ind
    A.horizon_base B.horizon_base A.horizon_jet B.horizon_jet A.gibbs_jet B.gibbs_jet AG BG

theorem genuine_source_gibbs_jet_from_independent_curves
    (A B:PhysicalHorizonResponseCurve M p u x sα)
    {G:(ℝ×ℝ)→ℝ} {F g:(ℝ×ℝ)→(ℝ×ℝ)}
    (D:DifferentiableAt ℝ G x)
    (ind:A.tangent.1*B.tangent.2-A.tangent.2*B.tangent.1≠0)
    (AG:∀ᶠ t in 𝓝 A.t,A.gibbs t=G (A.horizon t))
    (BG:∀ᶠ t in 𝓝 B.t,B.gibbs t=G (B.horizon t))
    (gx:g (F x)=x) (un:u≠0) (dn:M.det≠0)
    (gi:HasFDerivAt g ((M.horizonSourceEquiv p u un dn).symm:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)) (F x)):
    HasFDerivAt (G ∘ g) (physicalThermalWork sα M.N) (F x):=by
  have HD:=A.genuine_horizon_gibbs_jet_from_independent_curves B D ind AG BG
  rw [←gx] at HD
  apply (HD.comp (F x) gi).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  change physicalThermalWork sα M.N (M.horizonSourceJacobian p u ((M.horizonSourceEquiv p u un dn).symm v))=
    physicalThermalWork sα M.N v
  rw [←M.horizon_source_equiv_eq p u un dn]
  exact congrArg (physicalThermalWork sα M.N) ((M.horizonSourceEquiv p u un dn).apply_symm_apply v)

end PhysicalHorizonResponseCurve

#print axioms PhysicalHorizonResponseCurve.genuine_thermal_source_inverse_from_independent_curves
#print axioms PhysicalHorizonResponseCurve.genuine_source_gibbs_jet_from_independent_curves
end AdS4CFT3.Scalar.Thermal.Homogeneous

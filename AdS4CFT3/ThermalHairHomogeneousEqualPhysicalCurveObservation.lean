import AdS4CFT3.ThermalHairHomogeneousGenuineHorizonChartObservation

/-! Generic observation from two actual curve records whose canonical response and physical base indices agree. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

namespace PhysicalHorizonResponseCurve

def reindex {M M':RealStaticStateResponse} {p p' u u':ℝ} {x x' sα sα':ℝ×ℝ}
    (U:PhysicalHorizonResponseCurve M' p' u' x' sα')
    (m:M=M') (pp:p=p') (uu:u=u') (xx:x=x') (ss:sα=sα'):
    PhysicalHorizonResponseCurve M p u x sα where
  t:=U.t
  horizon:=U.horizon
  source:=U.source
  state:=U.state
  gibbs:=U.gibbs
  tangent:=U.tangent
  horizon_base:=xx.symm ▸ U.horizon_base
  state_base:=ss.symm ▸ U.state_base
  horizon_jet:=U.horizon_jet
  source_jet:=by rw [m,pp,uu];exact U.source_jet
  state_jet:=by rw [m,pp,uu];exact U.state_jet
  gibbs_jet:=by rw [m,pp,uu,ss];exact U.gibbs_jet

end PhysicalHorizonResponseCurve

theorem genuine_chart_observation_from_equal_curves
    {M M':RealStaticStateResponse} {p p' u u':ℝ} {x x' sα sα':ℝ×ℝ}
    {N:ℝ} {F S:(ℝ×ℝ)→(ℝ×ℝ)} {Gibbs:(ℝ×ℝ)→ℝ}
    (U₁:PhysicalHorizonResponseCurve M p u x sα)
    (U₂:PhysicalHorizonResponseCurve M' p' u' x' sα')
    (m:M=M') (pp:p=p') (uu:u=u') (xx:x=x') (ss:S x=sα') (s0:S x=sα) (hn:M.N=N)
    (ind:U₁.tangent.1*U₂.tangent.2-U₁.tangent.2*U₂.tangent.1≠0)
    (AF:∀ᶠ s in 𝓝 U₁.t,U₁.source s=F (U₁.horizon s))
    (BF:∀ᶠ s in 𝓝 U₂.t,U₂.source s=F (U₂.horizon s))
    (AS:∀ᶠ s in 𝓝 U₁.t,U₁.state s=S (U₁.horizon s))
    (BS:∀ᶠ s in 𝓝 U₂.t,U₂.state s=S (U₂.horizon s))
    (AG:∀ᶠ s in 𝓝 U₁.t,U₁.gibbs s=Gibbs (U₁.horizon s))
    (BG:∀ᶠ s in 𝓝 U₂.t,U₂.gibbs s=Gibbs (U₂.horizon s)):
    ∃O:GenuineHorizonChartObservation N F S Gibbs x,
      O.response=M∧O.p=p∧O.u=u∧O.A.tangent=U₁.tangent∧O.B.tangent=U₂.tangent:=by
  let A:=U₁.reindex (M:=M) rfl rfl rfl rfl s0
  let B:=U₂.reindex m pp uu xx ss
  let O:GenuineHorizonChartObservation N F S Gibbs x:=⟨M,hn,p,u,A,B,ind,AF,BF,AS,BS,AG,BG⟩
  exact ⟨O,rfl,rfl,rfl,rfl,rfl⟩

#print axioms genuine_chart_observation_from_equal_curves
end AdS4CFT3.Scalar.Thermal.Homogeneous

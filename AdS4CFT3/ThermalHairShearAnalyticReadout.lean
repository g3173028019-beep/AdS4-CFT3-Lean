import AdS4CFT3.ThermalHairShearFrequencyEnvelope
import AdS4CFT3.ThermalHairShearOpticalResponse
import AdS4CFT3.ThermalHairJostHolomorphicUV
import AdS4CFT3.ThermalHairJostBoundaryAbsorption

/-!
# Strong retarded shear response through the compact angular spectrum

The boundary integrals of the nonuniform gravitational radial pencil
have a common tail bound in a bounded complex frequency window. Taking
their limit preserves holomorphy for Re z>0 and relative continuity all
the way to Re z=0. The nonvanishing boundary drive proved from horizon
power removes poles even at nonzero real frequency. For the compact
hyperbolic horizon the physical parameter is q=√(λ+2), not a continuum
of spatial plane waves.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Shear
open Set Filter
open scoped Topology

variable {R k D0 : ℝ} {D S τ : ℝ→ℝ}

def incomingSusceptibility (G : ArealData R k D0 D S τ) (q : ℝ) (z : ℂ) :=
  susceptibility R S (staticShear G q 1 z)

def sourceCurve (G : ArealData R k D0 D S τ) (q : ℝ) (z : ℂ) :=
  boundarySource R S (staticShear G q 1 z)
def responseCurve (G : ArealData R k D0 D S τ) (q : ℝ) (z : ℂ) :=
  boundaryMomentum R S (staticShear G q 1 z)

theorem strong_readouts_analytic (G : ArealData R k D0 D S τ) (U : AdSEnd R D S) (q : ℝ)
    {v : ℂ} (vp : 0<v.re) : AnalyticAt ℂ (sourceCurve G q) v ∧ AnalyticAt ℂ (responseCurve G q) v := by
  let Ω:=Metric.ball v 1 ∩ {z : ℂ | 0<z.re}
  have O:IsOpen Ω:=Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have ov:v∈Ω:=⟨Metric.mem_ball_self zero_lt_one,vp⟩
  have bound:∀ z∈Ω,0≤z.re ∧ ‖z‖≤‖v‖+1:=by
    intro z h
    exact Jost.edge_window_bound v z ⟨(show 0<z.re from h.2).le,h.1⟩
  obtain ⟨d,cap,rd,F,C0,CI,M⟩:=shear_spectral_envelope G U q bound
  let ψ:=staticShear G q 1
  have T:AnalyticAt ℂ (fun z=>(limUnder atTop (Y R S (ψ z)),limUnder atTop (J R S (ψ z)))) v:=by
    apply Jost.holomorphic_transfer_constants O ov F C0 CI M
    intro r e z hz
    exact ((finite_transfer_frequency G q (rd.trans e)).2 z hz.2).differentiableAt.differentiableWithinAt
  exact ⟨analyticAt_fst.comp T,(analyticAt_snd.comp T).neg⟩

theorem strong_readouts_continuous (G : ArealData R k D0 D S τ) (U : AdSEnd R D S) (q : ℝ) :
    ContinuousOn (sourceCurve G q) Jost.retardedDomain ∧ ContinuousOn (responseCurve G q) Jost.retardedDomain := by
  let ψ:=staticShear G q 1
  have T:ContinuousOn (fun z=>(limUnder atTop (Y R S (ψ z)),limUnder atTop (J R S (ψ z)))) Jost.retardedDomain:=by
    intro v vp
    obtain ⟨d,cap,rd,F,C0,CI,M⟩:=shear_spectral_envelope G U q (Jost.edge_window_bound v)
    have c:=Jost.continuous_transfer_constants F C0 CI M
      (fun r e=>(finite_transfer_frequency G q (rd.trans e)).1.mono (fun _ h=>h.1))
    exact (continuousWithinAt_inter (Metric.ball_mem_nhds v zero_lt_one)).mp
      (c v ⟨vp,Metric.mem_ball_self zero_lt_one⟩)
  exact ⟨continuous_fst.comp_continuousOn T,(continuous_snd.comp_continuousOn T).neg⟩

theorem retarded_shear_analytic (G : ArealData R k D0 D S τ) (U : AdSEnd R D S) (q : ℝ)
    (d : ∀ r,R<r → 0≤D r) {z : ℂ} (p : 0<z.re) :
    AnalyticAt ℂ (incomingSusceptibility G q) z := by
  obtain ⟨j,π⟩:=strong_readouts_analytic G U q p
  have nz:z≠0:=fun h=>by simpa [h] using p
  exact π.div j (nonzero_boundary_drive G U q p.le nz d)

theorem retarded_shear_edge (G : ArealData R k D0 D S τ) (U : AdSEnd R D S) (q : ℝ)
    (d : ∀ r,R<r → 0≤D r) {z : ℂ} (p : 0≤z.re) (nz : z≠0) :
    Tendsto (incomingSusceptibility G q) (𝓝[Jost.retardedDomain]z) (𝓝 (incomingSusceptibility G q z)) := by
  obtain ⟨j,π⟩:=strong_readouts_continuous G U q
  exact (π z p).div (j z p) (nonzero_boundary_drive G U q p nz d)

/-- Real subtraction contacts shift the entire retarded function by
a real constant, preserving both analyticity and its absorptive part. -/
theorem contact_retarded (G : ArealData R k D0 D S τ) (U : AdSEnd R D S) (q c : ℝ)
    (d : ∀ r,R<r → 0≤D r) {z : ℂ} (vp : 0<z.re) :
    AnalyticAt ℂ (fun w=>incomingSusceptibility G q w-(c:ℂ)) z ∧
    (incomingSusceptibility G q z-(c:ℂ)).im=(incomingSusceptibility G q z).im := by
  exact ⟨(retarded_shear_analytic G U q d vp).fun_sub analyticAt_const,by simp⟩

#print axioms retarded_shear_analytic
#print axioms retarded_shear_edge
end AdS4CFT3.Scalar.Thermal.Shear

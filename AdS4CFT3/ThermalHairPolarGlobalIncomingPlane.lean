import AdS4CFT3.ThermalHairPolarGlobalCanonicalSpectralData
import AdS4CFT3.ThermalHairPolarPhysicalScaleEquivalence

/-!
# The global canonical boundary map represents the physical incoming plane

Turn each cutoff-independent five-coordinate observation into a genuine
traced, future-regular Einstein–KG mode with its prescribed horizon
amplitudes. This treats the finite BF renormalization scale explicitly
and derives the unscaled scalar falloff from its strong trace. The two
globally chosen pure polarizations can consequently be used as an actual
source plane, with a common definition at all positive growth exponents.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Frequency FiniteTransfer
open scoped Topology

def fromReadings (q : ℂ→Cell) : BoundaryChannels :=
  ⟨fun z=>q z 0,fun z=>q z 1,fun z=>q z 2,fun z=>q z 3,fun z=>q z 4⟩

theorem readings_fromReadings (q : ℂ→Cell) (z : ℂ) : (fromReadings q).readings z=q z:=by funext i;fin_cases i <;> rfl

theorem fromReadings_analytic {q : ℂ→Cell} {z : ℂ} (j : AnalyticAt ℂ q z) : (fromReadings q).IsAnalyticAt z:=by
  have p (i : Fin 5) : AnalyticAt ℂ (fun y=>q y i) z:=by
    apply ContDiffAt.analyticAt
    exact (contDiffAt_pi.mp j.contDiffAt) i
  exact ⟨p 0,p 1,p 2,p 3,p 4⟩

namespace StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam μ : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

def normalizedChannel (lam : ℝ) (C V : ℂ) : BoundaryChannels:=fromReadings (H.globalReadings lam C V)

theorem physical_trace_from_reading {z C V : ℂ} {Q : BoundaryChannels} (m : 0<μ) (nz : z≠0)
    (A : H.PhysicalReadings lam z C V (Q.readings z)) :
    ∃w : ℝ→Cell,∃a : ℝ→Advanced,∃t : Advanced,t.size=C ∧ t.matter=V ∧
      TracedMode R γ lam d s Z p (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r))
        (fun r=>Real.log (r/μ)) (fun r=>r^(3/2:ℝ)) (fun r=>exp (z*(τ r:ℂ))) z
        (Q.m z) (Q.h z) (Q.j z) (Q.alpha z) (Q.betaAt μ z) w a t :=by
  obtain ⟨b,G,w,⟨u,ru,ub,field,P,eq,near⟩,M,X⟩:=A
  have K:=true_slab H.tip G ub H.density H.background H.field H.clock
  obtain ⟨c,v,I,_⟩:=actual_horizon_packet (Z:=Z) (p:=p) (b:=fun r=>quarticPrime g (φ r)) (τ:=τ) eq K.radius K.speed nz K.rows
  have same:w=ᶠ[𝓝[>]R]seedWave ru.le s τ z P:=by filter_upwards [Ioo_mem_nhdsGT ru] with r h using near h
  refine ⟨w,smoothAdvanced ru.le P,advancedAt P (horizonPoint ru.le),c,v,same_wave_at_scale Q zero_lt_one m ?_⟩
  have E:BFPacket (reField (fun r=>Real.log (r/1))) (reField (fun r=>r^(3/2:ℝ))) (reField s) w (Q.alpha z) (Q.beta z):=X
  refine ⟨field,Ingoing.replace_near_horizon I same,M,?_,scalar_unscaled_decay zero_lt_one E.response⟩
  simpa [BoundaryChannels.betaAt] using E

theorem readings_plane (mp : 0<μ) {z : ℂ} (nz : z≠0) {U V : BoundaryChannels}
    (P : H.PhysicalReadings lam z 1 0 (U.readings z)) (Q : H.PhysicalReadings lam z 0 1 (V.readings z)) :
    Realized R γ lam d s Z p (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r))
      (fun r=>Real.log (r/μ)) (fun r=>r^(3/2:ℝ)) τ z (realizedSources U V μ z) :=by
  obtain ⟨_,_,_,c,v,A⟩:=H.physical_trace_from_reading mp nz P
  obtain ⟨_,_,_,c',v',B⟩:=H.physical_trace_from_reading mp nz Q
  exact realize_columns (S:=realizedSources U V μ z) A B c v c' v'

theorem global_channel_physical (F : GeometricRates d s Z φ p) (gp : 0≤γ) (lp : 0<lam)
    (C V : ℂ) {z : ℂ} (hz : 0<z.re) :
    let Q:=H.normalizedChannel lam C V;Q.IsAnalyticAt z ∧ H.PhysicalReadings lam z C V (Q.readings z) :=by
  have G:=H.global_incoming_holomorphic F gp lp C V
  exact ⟨fromReadings_analytic (G.1 z hz),by dsimp only [normalizedChannel];rw [readings_fromReadings];exact G.2 z hz⟩

theorem global_plane (F : GeometricRates d s Z φ p) (gp : 0≤γ) (lp : 0<lam) (mp : 0<μ) {z : ℂ} (hz : 0<z.re) :
    let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
    Realized R γ lam d s Z p (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r))
      (fun r=>Real.log (r/μ)) (fun r=>r^(3/2:ℝ)) τ z (realizedSources U V μ z) :=
  H.readings_plane mp (fun e=>by simpa [e] using hz) (H.global_channel_physical F gp lp 1 0 hz).2 (H.global_channel_physical F gp lp 0 1 hz).2

end StationaryHair
#print axioms StationaryHair.global_plane
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window

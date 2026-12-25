import AdS4CFT3.TwistedVacuumProbeLaw
import AdS4CFT3.TwistedVacuumProbeStencil
/-! # Sharp microscopic pair counts at fixed unscaled separation
The positive second-divided-difference sandwich removes the smooth
quadratic probe without interchanging a derivative with a large-N limit.
It gives the flat distance intensity on every positive radial interval. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Filter Finset Real
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
def neighborCount {N:ℕ}(w:Point N)(f:ℝ→ℝ)(R:ℝ):ℝ:=localPairForm w f (fun s=>if s≤R then 1 else 0)
theorem second_limit (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))(f:ℝ→ℝ)(hf:Continuous f)
    (fb:∀x,f x∈Set.Icc 0 1){B:ℝ}(b0:0≤B)(hb:B<Λ)(supp:∀x,B < |x|→f x=0){R h:ℝ}(hp:0<h)(hR:h<R):
    Tendsto (fun N=>localPairForm (w N) f (secondProbe R h)) atTop (𝓝 (2*R*rho0*uniformAverage f)):=by
  have l(r:ℝ)(hr:0<r):=actual_pair_probe_limit w S f hf fb b0 hb supp hr
  have H:=(((l (R+h) (by linarith)).sub ((l R (hp.trans hR)).const_mul 2)).add (l (R-h) (by linarith))).div_const (h^2)
  have e:(probeMoment (R+h)*rho0*uniformAverage f-2*(probeMoment R*rho0*uniformAverage f)+probeMoment (R-h)*rho0*uniformAverage f)/h^2=2*R*rho0*uniformAverage f:=by unfold probeMoment;field_simp [hp.ne'] <;>ring
  rw [e] at H;simpa only [centered_stat] using H
theorem actual_neighbor_count_limit (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))(f:ℝ→ℝ)(hf:Continuous f)
    (fb:∀x,f x∈Set.Icc 0 1){B R:ℝ}(b0:0≤B)(hb:B<Λ)(supp:∀x,B < |x|→f x=0)(rp:0<R):
    Tendsto (fun N=>neighborCount (w N) f R) atTop (𝓝 (2*R*rho0*uniformAverage f)):=by
  let A:=2*rho0*uniformAverage f
  rw [Metric.tendsto_nhds];intro ε ep
  let h:=min (R/4) (ε/(4*(|A|+1)))
  have h0:0<h:=lt_min (by positivity) (by positivity)
  have hbR:2*h<R:=by have:=min_le_left (R/4) (ε/(4*(|A|+1)));change 2*min _ _ < R;linarith
  have he:h*|A|≤ε/4:=by
    have h1:h≤ε/(4*(|A|+1)):=min_le_right ..
    have z:0<4*(|A|+1):=by positivity
    have h2:=(le_div_iff₀ z).mp h1;linarith
  have hA:|h*A|≤ε/4:=by rw [abs_mul,abs_of_pos h0];exact he
  have lo:=second_limit w S f hf fb b0 hb supp (R:=R-h) h0 (by linarith)
  have hi:=second_limit w S f hf fb b0 hb supp (R:=R+h) h0 (by linarith)
  have eg:0<ε/4:=by positivity
  filter_upwards [Metric.tendsto_nhds.mp lo (ε/4) eg,Metric.tendsto_nhds.mp hi (ε/4) eg] with N a b
  have b1:=localPairForm_mono (w N) f (fun x=>(fb x).1) (fun s sp=>(positive_probe_sandwich (R:=R) h0 hbR.le sp).1)
  have b2:=localPairForm_mono (w N) f (fun x=>(fb x).1) (fun s sp=>(positive_probe_sandwich (R:=R) h0 hbR.le sp).2)
  change _≤neighborCount (w N) f R at b1;change neighborCount (w N) f R≤_ at b2
  rw [Real.dist_eq,abs_lt] at a b ⊢
  have ea:2*(R-h)*rho0*uniformAverage f=2*R*rho0*uniformAverage f-h*A:=by dsimp [A];ring
  have eb:2*(R+h)*rho0*uniformAverage f=2*R*rho0*uniformAverage f+h*A:=by dsimp [A];ring
  rw [ea] at a;rw [eb] at b
  exact ⟨by linarith only [a.1,b1,(abs_le.mp hA).2,ep],by linarith only [b.2,b2,(abs_le.mp hA).2,ep]⟩
theorem genuine_microscopic_neighbor_count (f:ℝ→ℝ)(hf:Continuous f)(fb:∀x,f x∈Set.Icc 0 1){B R:ℝ}
    (B0:0≤B)(Bi:B<Λ)(supp:∀x,B < |x|→f x=0)(Rp:0<R):
    Tendsto (fun N=>neighborCount (genuineVacuum N) f R) atTop (𝓝 (2*R*rho0*uniformAverage f)):=
  actual_neighbor_count_limit genuineVacuum genuineVacuum_state f hf fb B0 Bi supp Rp
#print axioms genuine_microscopic_neighbor_count
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy


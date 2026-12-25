import AdS4CFT3.TwistedFlavorWeightedGramLaw
import AdS4CFT3.TwistedVacuumProbeStencil
/-! # Resolved local pair-separation counts on the true split-fugacity root
The Gram law determines the distribution of microscopic distances, not
just one test. Positivity brackets a sharp ball by second differences
at nearby radii, giving the Lebesgue factor 2R against rho².
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def pairTest {N:ℕ} (w:Point N) (f:ℝ→ℝ) := localPairForm w (fun t=>f (-t))
def weightedNeighbor {N:ℕ} (w:Point N) (f:ℝ→ℝ) (R:ℝ) :=
  pairTest w f (fun s=>if s≤R then 1 else 0)

theorem negative_chart {N:ℕ} (w:Point N) (i:Fin N) : -radialX w i=position w i:=by unfold radialX position;ring

theorem original_gram_form {N:ℕ} (w:Point N) (f:ℝ→ℝ) (R:ℝ) :
    pairObservable w (fun x=>f (-x)) R=siteGram w R (fun i=>f (position w i)) := by
  unfold pairObservable siteGram gramPair sizeScale
  simp only [negative_chart,←mul_div_assoc,←sum_div]

private theorem second_physical_limit {k:ℕ} (hk:0<k) {p:Region} {η R h:ℝ}
    (ha:0<p.α) (hb:0<p.β) (hη:Independent.allowed p η) (hp:0<h) (hR:h<R)
    (w:∀N,Point N) (S:∀N,Baryonic.State p (levelTime k hk) η (w N))
    {f:ℝ→ℝ} (fc:Continuous f) {B:ℝ} (fb:∀t,f t∈Set.Icc 0 B) :
    Tendsto (fun N=>pairTest (w N) f (secondProbe R h)) atTop
      (𝓝 (2*R*weightedSquareProfile (sortedD p η) k f)) := by
  let J:=weightedSquareProfile (sortedD p η) k f
  have l(r:ℝ)(rp:0<r):Tendsto (fun N=>pairObservable (w N) (fun x=>f (-x)) r) atTop (𝓝 (J*probeMoment r)):=by
    simp only [original_gram_form];exact actual_weighted_gram hk ha hb hη rp w S fc fb
  have H:=(((l (R+h) (by linarith)).sub ((l R (hp.trans hR)).const_mul 2)).add (l (R-h) (by linarith))).div_const (h^2)
  have e:(J*probeMoment (R+h)-2*(J*probeMoment R)+J*probeMoment (R-h))/h^2=2*R*J:=by
    unfold probeMoment;field_simp [hp.ne'] <;>ring
  rw [e] at H
  simpa only [pairTest,centered_stat] using H

theorem true_weighted_neighbor_count {k:ℕ} (hk:0<k) {p:Region} {η R:ℝ}
    (ha:0<p.α) (hb:0<p.β) (hη:Independent.allowed p η) (rp:0<R)
    (w:∀N,Point N) (S:∀N,Baryonic.State p (levelTime k hk) η (w N))
    {f:ℝ→ℝ} (fc:Continuous f) {B:ℝ} (fb:∀t,f t∈Set.Icc 0 B) :
    Tendsto (fun N=>weightedNeighbor (w N) f R) atTop
      (𝓝 (2*R*weightedSquareProfile (sortedD p η) k f)) := by
  let J:=weightedSquareProfile (sortedD p η) k f;let A:=2*J
  apply Metric.tendsto_nhds.mpr;intro ε ep
  let h:=min (R/4) (ε/(4*(|A|+1)))
  have hp:0<h:=lt_min (by positivity) (by positivity)
  have hbR:2*h<R:=by have e:=min_le_left (R/4) (ε/(4*(|A|+1)));change 2*min _ _<R;linarith
  have tiny:h*|A|≤ε/4:=by
    have e:=min_le_right (R/4) (ε/(4*(|A|+1)))
    have d:0<4*(|A|+1):=by positivity
    have z:=(le_div_iff₀ d).mp e
    change min _ _*|A|≤_
    linarith only [z,hp.le]
  have a0:|h*A|≤ε/4:=by rwa [abs_mul,abs_of_pos hp]
  have lo:=second_physical_limit hk ha hb hη (R:=R-h) hp (by linarith) w S fc fb
  have hi:=second_physical_limit hk ha hb hη (R:=R+h) hp (by linarith) w S fc fb
  have eg:0<ε/4:=by linarith
  filter_upwards [Metric.tendsto_nhds.mp lo (ε/4) eg,Metric.tendsto_nhds.mp hi (ε/4) eg] with N a b
  have left:=localPairForm_mono (w N) (fun z=>f (-z)) (fun z=>(fb _).1) (fun s sp=>(positive_probe_sandwich (R:=R) hp hbR.le sp).1)
  have right:=localPairForm_mono (w N) (fun z=>f (-z)) (fun z=>(fb _).1) (fun s sp=>(positive_probe_sandwich (R:=R) hp hbR.le sp).2)
  change pairTest (w N) f _≤weightedNeighbor (w N) f R at left
  change weightedNeighbor (w N) f R≤pairTest (w N) f _ at right
  rw [Real.dist_eq,abs_lt] at a b ⊢
  change -ε<weightedNeighbor (w N) f R-2*R*J ∧ weightedNeighbor (w N) f R-2*R*J<ε
  change -(ε/4)< _-2*(R-h)*J ∧ _ at a
  change _ ∧ _-2*(R+h)*J<ε/4 at b
  have eq:2*(R-h)*J=2*R*J-h*A:=by dsimp [A];ring
  have eq':2*(R+h)*J=2*R*J+h*A:=by dsimp [A];ring
  rw [eq] at a;rw [eq'] at b
  exact ⟨by linarith only [a.1,left,(abs_le.mp a0).2,ep],by linarith only [b.2,right,(abs_le.mp a0).2,ep]⟩

theorem actual_physical_shell {k:ℕ} (hk:0<k) {p:Region} {η u v:ℝ}
    (ha:0<p.α) (hb:0<p.β) (hη:Independent.allowed p η) (up:0<u) (uv:u≤v)
    (w:∀N,Point N) (S:∀N,Baryonic.State p (levelTime k hk) η (w N))
    {f:ℝ→ℝ} (fc:Continuous f) {B:ℝ} (fb:∀t,f t∈Set.Icc 0 B) :
    Tendsto (fun N=>pairTest (w N) f (fun s=>if u<s ∧ s≤v then 1 else 0)) atTop
      (𝓝 (2*(v-u)*weightedSquareProfile (sortedD p η) k f)) := by
  let K:=fun r:ℝ=>fun s:ℝ=>if s≤r then (1:ℝ) else 0
  have id:(fun s:ℝ=>if u<s ∧ s≤v then (1:ℝ) else 0)=K v-K u:=by
    funext s;change _=K v s-K u s
    by_cases su:s≤u
    · simp [K,su,su.trans uv,not_lt.mpr su]
    · by_cases sv:s≤v <;>simp [K,su,sv,lt_of_not_ge su]
  rw [id]
  simp_rw [map_sub]
  have a:=true_weighted_neighbor_count hk ha hb hη (up.trans_le uv) w S fc fb
  have b:=true_weighted_neighbor_count hk ha hb hη up w S fc fb
  have m:=a.sub b
  rw [show 2*(v-u)*weightedSquareProfile (sortedD p η) k f=2*v*weightedSquareProfile (sortedD p η) k f-2*u*weightedSquareProfile (sortedD p η) k f by ring]
  exact m
#print axioms actual_physical_shell
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

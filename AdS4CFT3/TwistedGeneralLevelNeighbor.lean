import AdS4CFT3.TwistedGeneralLevelProbeLaw
import AdS4CFT3.TwistedVacuumNeighborLaw
/-! Positive finite differences prove the genuine microscopic neighbor
measure at fixed level without differentiating a limiting function. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Filter Finset
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
def levelLocalPairForm {N:ℕ}(K:ℕ)(w:Point N)(f:ℝ→ℝ):(ℝ→ℝ)→ₗ[ℝ]ℝ where
  toFun F:=(∑i,∑j,f (levelRadialX K w i)*F |rpart w i-rpart w j|)/((N:ℝ)*(K:ℝ)*levelWidth K N)
  map_add' F G:=by simp only [Pi.add_apply,mul_add,sum_add_distrib,add_div]
  map_smul' c F:=by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,←mul_div_assoc];congr 1
    rw [Finset.mul_sum];apply sum_congr rfl;intro i _;rw [Finset.mul_sum];apply sum_congr rfl;intro j _;ring
theorem level_localPairForm_mono {N:ℕ}(K:ℕ)(w:Point N)(f:ℝ→ℝ)(fp:∀x,0≤f x){F G:ℝ→ℝ}(mono:∀s,0≤s→F s≤G s):levelLocalPairForm K w f F≤levelLocalPairForm K w f G:=by
  apply div_le_div_of_nonneg_right _ (by unfold levelWidth;positivity);apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
  exact mul_le_mul_of_nonneg_left (mono _ (abs_nonneg _)) (fp _)
theorem level_centered_stat {N:ℕ}(K:ℕ)(w:Point N)(f:ℝ→ℝ)(R h:ℝ):
    levelLocalPairForm K w f (secondProbe R h)=(levelPairObservable K w f (R+h)-2*levelPairObservable K w f R+levelPairObservable K w f (R-h))/h^2:=by
  unfold secondProbe;rw [map_smul,map_add,map_sub,map_nsmul];simp only [two_nsmul,smul_eq_mul]
  change (h^2)⁻¹*((levelPairObservable K w f (R+h)-(levelPairObservable K w f R+levelPairObservable K w f R))+levelPairObservable K w f (R-h))=_
  ring
def levelNeighborCount {N:ℕ}(K:ℕ)(w:Point N)(f:ℝ→ℝ)(R:ℝ):ℝ:=levelLocalPairForm K w f (fun s=>if s≤R then 1 else 0)
theorem level_second_limit (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N))(f:ℝ→ℝ)(hf:Continuous f)
    (fb:∀x,f x∈Set.Icc 0 1){B:ℝ}(b0:0≤B)(hb:B<Λ)(supp:∀x,B < |x|→f x=0){R h:ℝ}(hp:0<h)(hR:h<R):
    Tendsto (fun N=>levelLocalPairForm K (w N) f (secondProbe R h)) atTop (𝓝 (2*R*rho0*uniformAverage f)):=by
  have l(r:ℝ)(hr:0<r):=level_actual_pair_probe_limit K kp w S f hf fb b0 hb supp hr
  have H:=(((l (R+h) (by linarith)).sub ((l R (hp.trans hR)).const_mul 2)).add (l (R-h) (by linarith))).div_const (h^2)
  have e:(probeMoment (R+h)*rho0*uniformAverage f-2*(probeMoment R*rho0*uniformAverage f)+probeMoment (R-h)*rho0*uniformAverage f)/h^2=2*R*rho0*uniformAverage f:=by unfold probeMoment;field_simp [hp.ne'] <;>ring
  rw [e] at H;simpa only [level_centered_stat] using H
theorem level_neighbor_count_limit (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N))(f:ℝ→ℝ)(hf:Continuous f)
    (fb:∀x,f x∈Set.Icc 0 1){B R:ℝ}(b0:0≤B)(hb:B<Λ)(supp:∀x,B < |x|→f x=0)(rp:0<R):
    Tendsto (fun N=>levelNeighborCount K (w N) f R) atTop (𝓝 (2*R*rho0*uniformAverage f)):=by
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
  have lo:=level_second_limit K kp w S f hf fb b0 hb supp (R:=R-h) h0 (by linarith)
  have hi:=level_second_limit K kp w S f hf fb b0 hb supp (R:=R+h) h0 (by linarith)
  have eg:0<ε/4:=by positivity
  filter_upwards [Metric.tendsto_nhds.mp lo (ε/4) eg,Metric.tendsto_nhds.mp hi (ε/4) eg] with N a b
  have b1:=level_localPairForm_mono K (w N) f (fun x=>(fb x).1) (fun s sp=>(positive_probe_sandwich (R:=R) h0 hbR.le sp).1)
  have b2:=level_localPairForm_mono K (w N) f (fun x=>(fb x).1) (fun s sp=>(positive_probe_sandwich (R:=R) h0 hbR.le sp).2)
  change _≤levelNeighborCount K (w N) f R at b1;change levelNeighborCount K (w N) f R≤_ at b2
  rw [Real.dist_eq,abs_lt] at a b ⊢
  have ea:2*(R-h)*rho0*uniformAverage f=2*R*rho0*uniformAverage f-h*A:=by dsimp [A];ring
  have eb:2*(R+h)*rho0*uniformAverage f=2*R*rho0*uniformAverage f+h*A:=by dsimp [A];ring
  rw [ea] at a;rw [eb] at b
  exact ⟨by linarith only [a.1,b1,(abs_le.mp hA).2,ep],by linarith only [b.2,b2,(abs_le.mp hA).2,ep]⟩

#print axioms level_neighbor_count_limit
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

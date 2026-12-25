import AdS4CFT3.TwistedFlavorRadialLaw
/-! # No empirical probability is lost at radial infinity
This estimate is for the true finite eigenvalues. A bounded continuous
guard which is one outside a slightly enlarged chart has zero integral
against the exact density. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set Finset Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open scoped Topology
def chartRadius (D:Charges)(k:ℝ):ℝ:=max |start D k| |stop D k|+1
def escape (D:Charges)(k t:ℝ):ℝ:=min 1 (max 0 (|t|-max |start D k| |stop D k|))
theorem escape_range (D:Charges)(k t:ℝ):escape D k t∈Set.Icc 0 1:=⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
theorem escape_cont (D:Charges)(k:ℝ):Continuous (escape D k):=by unfold escape;fun_prop
theorem chart_pos (D:Charges)(k:ℝ):0<chartRadius D k:=by unfold chartRadius;linarith [le_max_left |start D k| |stop D k|,abs_nonneg (start D k)]
theorem escape_one {D:Charges}{k t:ℝ}(out:t∉Set.Icc (-chartRadius D k) (chartRadius D k)):escape D k t=1:=by
  have h:chartRadius D k < |t|:=lt_of_not_ge (fun e=>out (abs_le.mp e));unfold chartRadius at h
  unfold escape;exact min_eq_left ((show 1≤|t|-max |start D k| |stop D k| by linarith).trans (le_max_right ..))
theorem escape_average {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k):average D k (escape D k)=0:=by
  have zero(t:ℝ):escape D k t*rhoLevel D k t=0:=by
    by_cases out:t<start D k ∨ stop D k≤t
    · simp [outside_zero H ho hk out]
    · have inside:t∈Set.Icc (start D k) (stop D k):=⟨le_of_not_gt (fun h=>out (Or.inl h)),(lt_of_not_ge (fun h=>out (Or.inr h))).le⟩
      have l:=le_max_left |start D k| |stop D k|;have r:=le_max_right |start D k| |stop D k|
      have sz:|t|≤max |start D k| |stop D k|:=abs_le.mpr ⟨by linarith [neg_le_abs (start D k),inside.1],by linarith [le_abs_self (stop D k),inside.2]⟩
      simp [escape,max_eq_left (sub_nonpos.mpr sz)]
  simp [average,zero]
def outsideSet {N:ℕ}(w:Point N)(R:ℝ):Finset (Fin N):=univ.filter (fun i=>position w i∉Set.Icc (-R) R)
theorem outside_vanish {k:ℕ}(hk:0<k){p:Region}{η:ℝ}(h:Independent.allowed p η)(w:∀N,Point N)(S:∀N,Baryonic.State p (levelTime k hk) η (w N)):
    let R:=chartRadius (sortedD p η) k
    Tendsto (fun N=>((outsideSet (w N) R).card:ℝ)/(N:ℝ)) atTop (𝓝 0):=by
  intro R;let D:=sortedD p η
  have L:=genuine_radial_law hk h w S (escape_cont D k) (B:=1) (fun t=>by rw [abs_of_nonneg (escape_range D k t).1];exact (escape_range D k t).2)
  change Tendsto _ atTop (𝓝 (average D k (escape D k))) at L
  rw [escape_average (sorted_pos h) (sorted_order p η) (by exact_mod_cast hk)] at L
  apply squeeze_zero (fun _=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ L;intro N
  let f:=fun i=>escape D k (position (w N) i);let B:=outsideSet (w N) R
  have id:(B.card:ℝ)=∑i∈B,f i:=by
    have row(i:Fin N)(hi:i∈B):f i=1:=escape_one ((mem_filter.mp hi).2)
    rw [sum_congr rfl row];simp
  change (B.card:ℝ)/N≤(∑i,f i)/N;rw [id]
  exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun i _ _=>(escape_range D k _).1)) (Nat.cast_nonneg N)
#print axioms outside_vanish
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

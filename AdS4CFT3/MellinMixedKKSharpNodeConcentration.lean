import AdS4CFT3.MellinMixedKKTomographyStability
/-!
# Concentration of the finite charge histogram at a sharp detector cut

Weak convergence of continuous detectors does not on its own give explicit
errors for an angular step window. The resolution-N detector uses known
Bernstein masses at the N+1 charge nodes. Its activation at true optical
charge u has a binomial variance u(1−u)/N. Away from the discontinuity
we obtain positive upper and lower leakage bounds with no differentiability
assumption on the detector itself.
-/
namespace AdS4CFT3.MellinMixedKKSharpNodeConcentration
open Real Finset Filter Set MeasureTheory
open scoped unitInterval Interval Topology
open MellinMixedKKDetectorTomography
open MellinMixedKKInwardJets (jet)
open MellinMixedKKOpticalMoments (coord)
noncomputable section

/-- Whether a discrete charge node is accepted by the upper threshold. -/
def accepts {N:ℕ} (a:ℝ) (k:Fin (N+1)) : Prop := (bernstein.z k:ℝ)≤a
instance {N:ℕ} (a:ℝ) (k:Fin (N+1)) : Decidable (accepts a k):=inferInstanceAs (Decidable (_≤_))

def score (N:ℕ) (a:ℝ) (u:I) : ℝ :=
  ∑ k:Fin (N+1),if accepts a k then bernstein N k u else 0

def outside (N:ℕ) (a:ℝ) (u:I) : ℝ :=
  ∑ k:Fin (N+1),if accepts a k then 0 else bernstein N k u

theorem prob_split (N:ℕ) (a:ℝ) (u:I) : score N a u+outside N a u=1 := by
  unfold score outside;rw [←Finset.sum_add_distrib,←bernstein.probability N u]
  apply sum_congr rfl;intro k hk
  split_ifs <;> simp

theorem bounds (N:ℕ) (a:ℝ) (u:I) : 0≤score N a u ∧ score N a u≤1 := by
  have out:0≤outside N a u:=sum_nonneg fun k hk=>by split_ifs <;> positivity
  exact ⟨sum_nonneg (fun k hk=>by split_ifs <;> positivity),by linarith [prob_split N a u]⟩

theorem variance_cap (N:ℕ) (hN:0<N) (u:I) :
    ∑k:Fin (N+1),((u:ℝ)-(bernstein.z k:ℝ))^2*bernstein N k u ≤ 1/(4*(N:ℝ)) := by
  rw [bernstein.variance hN.ne' u]
  have pos:0<(N:ℝ):=by exact_mod_cast hN
  field_simp (disch:=positivity)
  nlinarith [sq_nonneg ((u:ℝ)-1/2)]

/-- One weighted Chebyshev bound on either chosen side of the cutoff. -/
theorem separated {N:ℕ} (hN:0<N) (u:I) (P:Fin (N+1)→Prop) [DecidablePred P]
    {δ:ℝ} (hp:0<δ) (dist:∀k,P k→δ^2≤((u:ℝ)-(bernstein.z k:ℝ))^2) :
    ∑k:Fin (N+1),(if P k then bernstein N k u else 0)≤1/(4*N*δ^2) := by
  have L : (∑k:Fin (N+1),if P k then bernstein N k u else 0)*δ^2 ≤
      ∑k:Fin (N+1),((u:ℝ)-(bernstein.z k:ℝ))^2*bernstein N k u := by
    rw [sum_mul];apply sum_le_sum;intro k hk
    split_ifs with h
    · simpa only [mul_comm (bernstein N k u)] using
        mul_le_mul_of_nonneg_right (dist k h) (bernstein_nonneg ..)
    · simp only [zero_mul];positivity
  have b:=L.trans (variance_cap N hN u)
  have npos:0<(N:ℝ):=by exact_mod_cast hN
  apply (le_div_iff₀ (by positivity)).2
  apply (mul_le_mul_iff_of_pos_right (show 0<(4:ℝ)*N by positivity)).mpr at b
  field_simp (disch:=positivity) at b
  linarith

theorem score_low {N:ℕ} (hN:0<N) (u:I) (a:ℝ) {δ:ℝ} (hp:0<δ)
    (h:a+δ≤u) : score N a u≤1/(4*N*δ^2) := by
  apply separated hN u _ hp
  intro k hk
  change (bernstein.z k:ℝ)≤a at hk
  have b : δ≤(u:ℝ)-(bernstein.z k:ℝ):=by linarith
  exact (sq_le_sq₀ hp.le (hp.le.trans b)).mpr b

theorem score_high {N:ℕ} (hN:0<N) (u:I) (a:ℝ) {δ:ℝ} (hp:0<δ)
    (h:(u:ℝ)+δ≤a) : 1-1/(4*N*δ^2)≤score N a u := by
  have L:=separated hN u (fun k=>¬accepts a k) hp (by
    intro k hk
    have z:(a:ℝ)<bernstein.z k:=lt_of_not_ge hk
    have b:δ≤(bernstein.z k:ℝ)-u:=by linarith
    have v:=(sq_le_sq₀ hp.le (hp.le.trans b)).mpr b
    nlinarith)
  have O:outside N a u≤1/(4*N*δ^2):=by simpa only [outside,ite_not] using L
  linarith [prob_split N a u]

/-- The optical coordinate is only quadratically separated at the
lowest support endpoint. A uniform angular error bound must allow this. -/
theorem separation {s t ε:ℝ} (s0:0≤s) (eps:0<ε) (gap:s+ε≤t) :
    coord s+ε^2/2≤coord t := by
  unfold coord
  have a:0≤t-s-ε:=by linarith
  have b:0≤t+s+ε:=by linarith
  nlinarith [mul_nonneg a b,mul_nonneg s0 eps.le]

theorem conversion {N:ℕ} (hN:0<N) {ε:ℝ} (he:0<ε) :
    1/(4*(N:ℝ)*(ε^2/2)^2)=1/((N:ℝ)*ε^4) := by ring

theorem lower_leak {N:ℕ} (hN:0<N) {s t ε:ℝ} (hs:s∈Set.Icc (0:ℝ) 1)
    (ht:t∈Set.Icc (0:ℝ) 1) (he:0<ε) (gap:s+ε≤t) :
    score N (coord s) (angle t) ≤1/((N:ℝ)*ε^4) := by
  rw [←conversion hN he]
  apply score_low hN _ _ (by positivity)
  rw [angle_on ht]
  exact separation hs.1 he gap

theorem upper_leak {N:ℕ} (hN:0<N) {s t ε:ℝ} (hs:s∈Set.Icc (0:ℝ) 1)
    (ht:t∈Set.Icc (0:ℝ) 1) (he:0<ε) (gap:t+ε≤s) :
    1-1/((N:ℝ)*ε^4) ≤ score N (coord s) (angle t) := by
  rw [←conversion hN he]
  apply score_high hN _ _ (by positivity)
  rw [angle_on ht]
  exact separation ht.1 he gap

#print axioms lower_leak
#print axioms upper_leak
end
end AdS4CFT3.MellinMixedKKSharpNodeConcentration

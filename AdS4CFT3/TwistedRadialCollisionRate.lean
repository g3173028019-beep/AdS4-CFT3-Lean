import AdS4CFT3.TwistedRadialMixedEnvelope
import AdS4CFT3.TwistedRadialLowerRate
/-!
# Only a subexponential collision regulator is needed at the upper end

The local complex bound is proportional to 1+1/δ_N, where δ_N regulates
distinct radial sites. We separate its logarithm from the harmless
powers of rank. Thus the upper rate vanishes whenever
log(1+1/δ_N) = o(sqrt N); an inverse polynomial spacing is more than
necessary. No condition here constrains angular self-pole clearances.
-/
noncomputable section
namespace AdS4CFT3.Twisted.RadialPinning
open Real Filter
open scoped Topology

def collisionConst (k K u : ℝ) : ℝ :=
  2*K+(|k|+K)^2/u

theorem collisionConst_pos (k : ℝ) {K u : ℝ} (hK : 0<K) (hu : 0<u) :
    0<collisionConst k K u := by unfold collisionConst;positivity

theorem spectral_cap_by_regulator (n : ℕ) (k : ℝ) {K u m : ℝ}
    (hK : 0<K) (hu : 0<u) (m1 : 1≤m) :
    spectralCap n k (K*m) u ≤ collisionConst k K u*((n:ℝ)+1)^4*m^2 := by
  let N := (n:ℝ)+1
  have N1 : 1≤N := by dsimp [N];linarith [Nat.cast_nonneg n (α:=ℝ)]
  have Np : 0<N := zero_lt_one.trans_le N1
  have nN : (n:ℝ)≤N := by dsimp [N];linarith
  have mp := zero_lt_one.trans_le m1
  have Nm : 1≤N*m := one_le_mul_of_one_le_of_one_le N1 m1
  have cap : driftCap n k (K*m) ≤ (|k|+K)*N*m := by
    have z := mul_le_mul_of_nonneg_left Nm (abs_nonneg k)
    dsimp [driftCap,N] at *
    nlinarith only [z]
  have cap0 : 0≤driftCap n k (K*m) := by unfold driftCap;positivity
  have b2 := pow_le_pow_left₀ cap0 cap 2
  have n2 := pow_le_pow_left₀ (Nat.cast_nonneg n (α:=ℝ)) nN 2
  have s2 := mul_le_mul n2 b2 (sq_nonneg _) (sq_nonneg _)
  have n4 : N≤N^4 := by simpa using pow_le_pow_right₀ N1 (by decide : 1≤4)
  have m2 : m≤m^2 := by simpa using pow_le_pow_right₀ m1 (by decide : 1≤2)
  have s1 := mul_le_mul (nN.trans n4) m2 mp.le (pow_nonneg Np.le _)
  have a := mul_le_mul_of_nonneg_left s1 (show 0≤2*K by positivity)
  calc
    spectralCap n k (K*m) u ≤ 2*K*(N^4*m^2)+(N^2*((|k|+K)*N*m)^2)/u := by
      unfold spectralCap
      exact add_le_add (by simpa [mul_comm,mul_left_comm,mul_assoc] using a)
        (div_le_div_of_nonneg_right s2 hu.le)
    _ = _ := by dsimp only [collisionConst,N];ring

theorem log_succ_root_decay :
    Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)/Real.sqrt n) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => Real.log 2/Real.sqrt n+Real.log (n:ℝ)/Real.sqrt n)
      atTop (𝓝 0) := by simpa using (const_root_decay (Real.log 2)).add log_root_decay
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards with n
    apply div_nonneg _ (Real.sqrt_nonneg _)
    apply Real.log_nonneg;linarith [Nat.cast_nonneg n (α:=ℝ)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have nr : 1≤(n:ℝ) := by exact_mod_cast hn
    have np : 0<(n:ℝ) := by linarith
    rw [←add_div,←Real.log_mul (by norm_num : (2:ℝ)≠0) np.ne']
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) (Real.sqrt_nonneg _)

theorem collision_budget_decay {C : ℝ} (hC : 0<C) (m : ℕ→ℝ)
    (hm : ∀ᶠ n : ℕ in atTop,0<m n)
    (small : Tendsto (fun n=>Real.log (m n)/Real.sqrt n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.log (C*((n:ℝ)+1)^4*(m n)^2)/Real.sqrt n) atTop (𝓝 0) := by
  have e := ((const_root_decay (Real.log C)).add (log_succ_root_decay.const_mul 4)).add (small.const_mul 2)
  apply (by simpa using e : Tendsto (fun n : ℕ => Real.log C/Real.sqrt n+
      4*(Real.log ((n:ℝ)+1)/Real.sqrt n)+2*(Real.log (m n)/Real.sqrt n)) atTop (𝓝 0)).congr'
  filter_upwards [hm] with n hn
  have p : 0<(n:ℝ)+1 := by positivity
  rw [Real.log_mul (mul_pos hC (pow_pos p _)).ne' (pow_ne_zero _ hn.ne'),
    Real.log_mul hC.ne' (pow_ne_zero _ p.ne'),Real.log_pow,Real.log_pow]
  push_cast
  ring

theorem complete_of_collision_control (f m : ℕ→ℝ) (k : ℝ) {K u : ℝ}
    (hK : 0<K) (hu : 0<u) (m1 : ∀ᶠ n : ℕ in atTop,1≤m n)
    (low : noNegativeRate f) (pos : ∀ᶠ n : ℕ in atTop,0<f n)
    (upper : ∀ᶠ n : ℕ in atTop,f n≤(spectralCap n k (K*m n) u)^n)
    (small : Tendsto (fun n=>Real.log (m n)/Real.sqrt n) atTop (𝓝 0)) :
    Tendsto (fun n=>Real.log (f n)/sizeScale n) atTop (𝓝 0) := by
  let C := collisionConst k K u
  have cp : 0<C := collisionConst_pos k hK hu
  have mp : ∀ᶠ n : ℕ in atTop,0<m n := m1.mono fun n h=>zero_lt_one.trans_le h
  apply complete_rate_of_upper f (fun n=>C*((n:ℝ)+1)^4*(m n)^2) low
  · filter_upwards [pos,mp] with n h p
    exact ⟨h,by positivity⟩
  · filter_upwards [m1,upper] with n h up
    have cap : 0≤spectralCap n k (K*m n) u := by
      have mm := zero_le_one.trans h
      unfold spectralCap
      positivity
    exact up.trans (pow_le_pow_left₀ cap (spectral_cap_by_regulator n k hK hu h) _)
  · exact collision_budget_decay cp m mp small

#print axioms complete_of_collision_control
end AdS4CFT3.Twisted.RadialPinning

import AdS4CFT3.SpectralFree

/-! # Centered pair expectations at the actual finite ranks
Positive and negative deformations of one exact Green kernel squeeze its
unperturbed expectation. This is not differentiation of an unproved limit. -/
noncomputable section
namespace AdS4CFT3.MassGas.Spectral
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Filter Set
open scoped Topology
def leadP (k:ℝ) (l:ℕ) (θ:ℝ) (m:ℕ) (s T : ℝ) : ℝ :=
  s*T/2 - (s/M k l θ m)^2*T^3/12*M k l θ m

theorem fixed_cutoff {k l m:ℕ} (hk:0<k) {θ:ℝ} (ht:good l θ) (hl:l<m) {s T b : ℝ}
    (hs : 0 ≤ s) (hs' : s < 1) (hT : 0 ≤ T) (hb : b < leadP k l θ m s T) :
    ∀ᶠ n : ℕ in atTop, b < (canonicalFree k n+θ*E k n l) / ((n:ℝ)*Real.sqrt n) := by
  let X : ℝ := S l θ m/2 + Real.log (1/(Real.pi*k*(1-s)))
  let Y : ℝ := (s/M k l θ m)^2*T/2*B k l θ m
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ => X/Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hnat)
  have h₂ : Tendsto (fun n : ℕ => Y/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnat
  have hlim : Tendsto (fun n : ℕ => leadP k l θ m s T-X/Real.sqrt n-Y/(n:ℝ)) atTop
      (𝓝 (leadP k l θ m s T)) := by simpa using (tendsto_const_nhds.sub h₁).sub h₂
  filter_upwards [hlim.eventually (Ioi_mem_nhds hb), eventually_gt_atTop (0:ℕ)] with n hn hn'
  have hnR : (0:ℝ) < n := by exact_mod_cast hn'
  have hsN : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hnR
  apply lt_of_lt_of_le (show b < leadP k l θ m s T-X/Real.sqrt n-Y/(n:ℝ) from hn)
  have h := lower hk ht hl n (show 0 ≤ T*Real.sqrt n from mul_nonneg hT (Real.sqrt_nonneg _)) hs hs'
  apply (le_div_iff₀ (mul_pos hnR hsN)).mpr
  apply le_trans _ h
  apply le_of_eq
  rw [sub_mul,sub_mul]
  have hX : X/Real.sqrt n*((n:ℝ)*Real.sqrt n)=X*n := by field_simp
  have hY : Y/(n:ℝ)*((n:ℝ)*Real.sqrt n)=Y*Real.sqrt n := by field_simp
  rw [hX,hY]
  have hcube : (T*Real.sqrt n)^3 = T^3*((n:ℝ)*Real.sqrt n) := by
    rw [mul_pow, pow_succ (Real.sqrt (n:ℝ)) 2,Real.sq_sqrt hnR.le]
  unfold cert leadP
  rw [hcube]
  dsimp only [X,Y]
  ring

/-- The sharp large-N lower bound for the exact Fredholm/reduced-matrix free energy,
without input about the quantum spectral Weyl law. Equivalently liminf F_N/N^(3/2)
is at least (π/3)√(2k). -/
theorem eventual_lower {k l:ℕ} (hk:0<k) {θ:ℝ} (ht:good l θ) (hDpos:0<Real.pi^2*(k:ℝ)+2*θ/modeRate k l) {b:ℝ}
    (hb : b < Real.sqrt (2*(Real.pi^2*(k:ℝ)+2*θ/modeRate k l))/3) :
    ∀ᶠ n : ℕ in atTop, b < (canonicalFree k n+θ*E k n l) / ((n:ℝ)*Real.sqrt n) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let T := Real.sqrt (2*(Real.pi^2*(k:ℝ)+2*θ/modeRate k l))
  let s (m : ℕ) : ℝ := 1-1/((m:ℝ)+1)
  let D := Real.pi^2*(k:ℝ)+2*θ/modeRate k l
  have hD : 0 < D := hDpos
  have hT : 0 ≤ T := sqrt_nonneg _
  have hT2 : T^2=2*D := by
    exact Real.sq_sqrt (mul_nonneg (by norm_num) hDpos.le)
  have hs (m : ℕ) : 0 ≤ s m ∧ s m < 1 := by
    have h : 0 < (m:ℝ)+1 := by positivity
    have h1 : 1/((m:ℝ)+1) ≤ 1 := (div_le_iff₀ h).2 (by push_cast; linarith [(Nat.cast_nonneg m : 0 ≤ (m:ℝ))])
    dsimp [s]; constructor <;> linarith [one_div_pos.mpr h]
  have hnat : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun m : ℕ => 1/((m:ℝ)+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnat
  have hsLim : Tendsto s atTop (𝓝 1) := by simpa [s] using (tendsto_const_nhds (x:=(1:ℝ))).sub hzero
  have hM : Tendsto (M k l θ) atTop (𝓝 D) := M_tendsto hk' l θ
  have hvalue : 1*T/2 - (1/D)^2*T^3/12*D = Real.sqrt (2*(Real.pi^2*(k:ℝ)+2*θ/modeRate k l))/3 := by
    rw [pow_succ T 2,hT2]
    calc _ = T/3 := by field_simp; ring
         _ = _ := rfl
  have hL : Tendsto (fun m => leadP k l θ m (s m) T) atTop (𝓝 (Real.sqrt (2*(Real.pi^2*(k:ℝ)+2*θ/modeRate k l))/3)) := by
    rw [← hvalue]
    exact (((hsLim.mul_const T).div_const 2).sub (((((hsLim.div hM hD.ne').pow 2).mul_const (T^3)).div_const 12).mul hM))
  obtain ⟨m,hm,hb'⟩ := ((eventually_gt_atTop l).and (hL.eventually (Ioi_mem_nhds hb))).exists
  exact fixed_cutoff hk ht hm (hs m).1 (hs m).2 hT hb'


/-- A two-sided supporting-line squeeze. Only a lower asymptotic bound on the perturbed
energy is needed, and it is harmless if the finite-rank derivatives are unknown. -/
lemma supporting_limit {f e:ℕ→ℝ} {F:ℝ→ℝ} {v:ℝ} (hf:Tendsto f atTop (𝓝 (F 0)))
    (hF:HasDerivAt F v 0)
    (hL:∀ᶠ t:ℝ in 𝓝 0,∀ b<F t,∀ᶠ n:ℕ in atTop,b<f n+t*e n) :
    Tendsto e atTop (𝓝 v) := by
  obtain ⟨hli,hri⟩:=hasDerivAt_iff_tendsto_slope_left_right.mp hF
  apply tendsto_order.2;constructor
  · intro u hu
    have hp:∀ᶠ t:ℝ in 𝓝[>] 0,0<t := self_mem_nhdsWithin
    obtain ⟨t,ht,hLt,hs⟩:=(hp.and ((hL.filter_mono nhdsWithin_le_nhds).and (hri.eventually (Ioi_mem_nhds hu)))).exists
    change u<slope F 0 t at hs;rw [slope_def_field,sub_zero,lt_div_iff₀ ht] at hs
    let b:=(F t+F 0+t*u)/2
    have hb:b<F t := by unfold b;nlinarith
    have hb':F 0<b-t*u := by unfold b;nlinarith
    filter_upwards [hLt b hb,hf.eventually (Iio_mem_nhds hb')] with n hn hn'
    have hh:f n<b-t*u:=hn';nlinarith
  · intro u hu
    have hp:∀ᶠ t:ℝ in 𝓝[<] 0,t<0 := self_mem_nhdsWithin
    obtain ⟨t,ht,hLt,hs⟩:=(hp.and ((hL.filter_mono nhdsWithin_le_nhds).and (hli.eventually (Iio_mem_nhds hu)))).exists
    change slope F 0 t<u at hs;rw [slope_def_field,sub_zero,div_lt_iff_of_neg ht] at hs
    let b:=(F t+F 0+t*u)/2
    have hb:b<F t := by unfold b;nlinarith
    have hb':F 0<b-t*u := by unfold b;nlinarith
    filter_upwards [hLt b hb,hf.eventually (Iio_mem_nhds hb')] with n hn hn'
    have hh:f n<b-t*u:=hn';nlinarith

def D (k:ℕ) := π^2*(k:ℝ)
def v (k:ℕ) (l:ℕ) := 2/(3*modeRate k l*sqrt (2*D k))
theorem profile_limit {k:ℕ} (hk:0<k) (l:ℕ) :
    Tendsto (fun n=>E k n l/Tilt.size n) atTop (𝓝 (v k l)) := by
  let c:=modeRate k l;have hc:0<c := rate_pos (by exact_mod_cast hk) _
  have hD:0<D k:=by unfold D;positivity
  let F (t:ℝ) := sqrt (2*(D k+2*t/c))/3
  have hF0:F 0=π/3*sqrt (2*(k:ℝ)) := by
    simp only [F,mul_zero,zero_div,add_zero,D]
    rw [show 2*(π^2*k)=π^2*(2*(k:ℝ)) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq Real.pi_pos.le];ring
  have hD' : HasDerivAt (fun t:ℝ=>D k+2*t/c) (2*1/c) 0 := ((hasDerivAt_id' 0).const_mul 2 |>.div_const c).const_add _
  have hF' : HasDerivAt F (v k l) 0 := by
    have hne:2*(D k+2*(0:ℝ)/c)≠0 := by simp;positivity
    apply (((hD'.const_mul 2).sqrt hne).div_const 3).congr_deriv
    simp only [mul_zero,zero_div,add_zero,mul_one,v,c];field_simp
  refine supporting_limit (f:=fun n=>canonicalFree k n/Tilt.size n) (F:=F) ?_ hF' ?_
  · rw [hF0];exact canonical_free_large_N hk
  · have hs : 0<strength l := div_pos (by norm_num) (oddFreq_pos _)
    have H₁:∀ᶠ t:ℝ in 𝓝 0,good l t := Ioi_mem_nhds (neg_lt_zero.mpr hs)
    have H₂:∀ᶠ t:ℝ in 𝓝 0,0<D k+2*t/c := hD'.continuousAt.tendsto.eventually (Ioi_mem_nhds (by simpa using hD))
    filter_upwards [H₁,H₂] with t ht hd b hb
    filter_upwards [eventual_lower hk ht hd hb] with n hn
    simpa only [Tilt.size,add_div,mul_div_assoc] using hn

end AdS4CFT3.MassGas.Spectral


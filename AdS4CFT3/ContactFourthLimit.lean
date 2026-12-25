import AdS4CFT3.TypicalPair
import AdS4CFT3.MirrorFourthJet

/-! # Genuine leading localized four-point function
The fourth derivative is computed before N→∞ and its fluctuating square
is controlled by super-polynomial concentration under the positive matrix law. -/
noncomputable section
namespace AdS4CFT3.MassGas.Centered
open AdS4CFT3.MassGas Oscillatory QuantumGas Spectral Mirror Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

lemma noise_bound {k n:ℕ} (x:Vec n) : |noise4 (point k x)|≤2*(n:ℝ)+20*(n:ℝ)^2 := by
  have hb (i j:Fin n) : |12*(point k x i j)^4-8*(point k x i j)^2|≤20 := by
    have h0:0≤point k x i j:=(point_mem k x).1 i j
    have h1:point k x i j≤1:=(point_mem k x).2 i j
    apply abs_le.mpr;constructor <;> nlinarith only [pow_nonneg h0 4,pow_nonneg h0 2,pow_le_one₀ h0 h1 (n:=4),pow_le_one₀ h0 h1 (n:=2)]
  have hcount : pairSum (fun _ _:Fin n=>(20:ℝ))≤20*(n:ℝ)^2 := by
    unfold pairSum
    calc _ ≤ ∑_i:Fin n,∑_j:Fin n,(20:ℝ) := Finset.sum_le_sum (fun i _=>Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros;norm_num))
         _ = _ := by simp;ring
  apply (abs_add_le ..).trans
  rw [abs_of_nonneg (show 0≤2*(n:ℝ) by positivity)]
  exact add_le_add_right ((pair_abs _ _ hb).trans hcount) _

lemma noise_typical {k:ℕ} (hk:0<k) :
    Tendsto (fun z:Config=>noise4 (point k z.2)/(Tilt.size z.1)^2) (typical k hk) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hN:Tendsto (fun z:Config=>(z.1:ℝ)) (typical k hk) atTop := tendsto_natCast_atTop_atTop.comp (rank_tendsto hk)
  have hzero:Tendsto (fun z:Config=>(22:ℝ)/(z.1:ℝ)) (typical k hk) (𝓝 0) := tendsto_const_nhds.div_atTop hN
  apply squeeze_zero' (.of_forall fun _=>norm_nonneg _) _ hzero
  filter_upwards [(rank_tendsto hk).eventually (eventually_gt_atTop (0:ℕ))] with z hn
  have hp:0<(z.1:ℝ):=by exact_mod_cast hn
  have h1:1≤(z.1:ℝ):=by exact_mod_cast hn
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (Tilt.size z.1)),size_sq]
  apply (div_le_div_of_nonneg_right (noise_bound z.2) (by positivity)).trans
  rw [div_le_div_iff₀ (by positivity) hp];nlinarith only [mul_nonneg (sq_nonneg (z.1:ℝ)) (sub_nonneg.mpr h1)]

def W4 (k n:ℕ) (x:Vec n) := jet4Obs k x/(Tilt.size n)^2
lemma W4_typical {k:ℕ} (hk:0<k) :
    Tendsto (fun z:Config=>W4 k z.1 z.2) (typical k hk) (𝓝 (3*(4*v k 0)^2)) := by
  have hd:=diagonal_vanishes.comp (rank_tendsto hk)
  have hP:=((hd.add ((typical_pair hk).const_mul 2)).pow 2).const_mul 3
  have H:=hP.add (noise_typical hk)
  convert H.congr (fun z=>show 3*(((z.1:ℝ)/Tilt.size z.1)+2*scaledPair k z)^2+noise4 (point k z.2)/(Tilt.size z.1)^2=W4 k z.1 z.2 by unfold W4 jet4Obs scaledPair;ring) using 1 <;> ring

lemma W4_bound {k n:ℕ} (hn:0<n) (x:Vec n) : |W4 k n x|≤49*(n:ℝ)^4 := by
  have hn1:1≤(n:ℝ):=by exact_mod_cast hn
  have hA:1≤Tilt.size n:=hn1.trans (nat_le_size hn)
  have hn2:0≤(n:ℝ):=by positivity
  have hn3:(n:ℝ)≤(n:ℝ)^2 := by nlinarith
  have hn4:(n:ℝ)^2≤(n:ℝ)^4 := by nlinarith only [mul_nonneg (sq_nonneg (n:ℝ)) (show 0≤(n:ℝ)^2-1 by nlinarith)]
  have hh := pair_bound (k:=k) x
  have hx:0≤(n:ℝ)+2*pairObs k x := by linarith only [hn2,hh.1]
  have hx':(n:ℝ)+2*pairObs k x≤3*(n:ℝ)^2 := by linarith only [hn3,hh.2]
  unfold W4;rw [abs_div,abs_of_nonneg (sq_nonneg (Tilt.size n))]
  apply (div_le_self (abs_nonneg _) (one_le_pow₀ hA)).trans
  apply (abs_add_le ..).trans
  rw [abs_of_nonneg (show 0≤3*((n:ℝ)+2*pairObs k x)^2 by positivity)]
  nlinarith only [pow_le_pow_left₀ hx hx' 2,noise_bound (k:=k) x,hn4,hn3]

theorem fourth_limit {k:ℕ} (hk:0<k) :
    Tendsto (fun n:ℕ=>(moment k n 4/16)/(Tilt.size n)^2) atTop (𝓝 (3*(Tilt.rate k)^2)) := by
  let w:=3*(4*v k 0)^2
  have H:=expectation hk (W4 k) w (fun n=>by unfold W4 jet4Obs noise4 point pairObs pairSum h scaled;fun_prop (disch:=intros;positivity)) (W4_typical hk)
    (C:=49+|w|) (d:=4) (by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn x
      have h1:1≤(n:ℝ):=by exact_mod_cast hn
      apply (abs_sub _ _).trans
      nlinarith only [W4_bound (k:=k) hn x,mul_nonneg (abs_nonneg w) (sub_nonneg.mpr (one_le_pow₀ (n:=4) h1))])
  have hval:(π/2)^4*w=3*(Tilt.rate k)^2 := by unfold w Tilt.rate;rw [spectral_prefactor hk];field_simp [pi_pos.ne'];ring
  rw [←hval];apply (H.const_mul ((π/2)^4)).congr;intro n
  rw [fourth_pair_identity hk];simp only [W4,integral_div];ring

theorem kurtosis {k:ℕ} (hk:0<k) :
    Tendsto (fun n:ℕ=>moment k n 4/(moment k n 2)^2) atTop (𝓝 3) := by
  have hr:0<Tilt.rate k:=by unfold Tilt.rate;positivity
  have h2:Tendsto (fun n:ℕ=>(moment k n 2/4)/Tilt.size n) atTop (𝓝 (Tilt.rate k)) := by
    apply (hessian_limit hk).congr;intro n;rw [hessian_pair hk,centered_pair_identity hk]
  have H:=(fourth_limit hk).div (h2.pow 2) (pow_ne_zero _ hr.ne')
  have he:3*Tilt.rate k^2/(Tilt.rate k)^2=3:=by field_simp
  rw [he] at H;apply H.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  dsimp;field_simp [(size_pos hn).ne',(second_positive hk hn).ne'];ring

end AdS4CFT3.MassGas.Centered

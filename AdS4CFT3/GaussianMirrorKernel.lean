import AdS4CFT3.TypicalPair
/-! # Microscopic Fourier scale of the positive mirror
At mass m=O(N^{-3/4}) the exact normalized partition integrand tends on
typical configurations to its Gaussian characteristic function. -/
noncomputable section
namespace AdS4CFT3.MassGas.Fluctuation
open AdS4CFT3.MassGas Oscillatory QuantumGas Spectral Mirror Real MeasureTheory Filter Set Two
open scoped Topology

def source (a:ℝ) (n:ℕ) := a/sqrt (Tilt.size n)
def small (a:ℝ) (n:ℕ) := sinh (source a n)^2
def productLog {n:ℕ} (k:ℕ) (s:ℝ) (x:Vec n) := pairSum (fun i j=>log (1+s*h (scaled k x i-scaled k x j)))
def shapeN {n:ℕ} (k:ℕ) (a:ℝ) (x:Vec n) := shape (source a n,point k x)

lemma source_zero (a:ℝ) : Tendsto (source a) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp size_atTop)
lemma small_zero (a:ℝ) : Tendsto (small a) atTop (𝓝 0) := by
  unfold small
  simpa [Function.comp_def] using (continuous_sinh.continuousAt.tendsto.comp (source_zero a)).pow 2
lemma size_small (a:ℝ) : Tendsto (fun n=>Tilt.size n*small a n) atTop (𝓝 (a^2)) := by
  have h := ((sinhc_analytic 0).continuousAt.tendsto.comp (source_zero a)).pow 2
  rw [sinhc_zero,one_pow] at h
  have H:=h.const_mul (a^2)
  rw [mul_one] at H;apply H.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let r:=sqrt (Tilt.size n)
  have hr:0<r:=sqrt_pos.mpr (size_pos hn)
  have hr2:r^2=Tilt.size n:=sq_sqrt (size_pos hn).le
  by_cases ha:a=0
  · subst a;simp [source,small]
  · have hne:source a n≠0:=div_ne_zero ha hr.ne'
    change a^2*sinhc (source a n)^2=Tilt.size n*small a n
    rw [sinhc_off hne,small,←hr2];change a^2*(sinh (a/r)/(a/r))^2=r^2*sinh (a/r)^2
    field_simp
lemma diagonal_log_zero (a:ℝ) : Tendsto (fun n:ℕ=>(n:ℝ)*log (cosh (source a n))) atTop (𝓝 0) := by
  have H:=Centered.diagonal_vanishes.mul (size_small a)
  rw [zero_mul] at H
  apply squeeze_zero' (.of_forall fun n=>mul_nonneg (Nat.cast_nonneg _) (log_nonneg (one_le_cosh _))) _ H
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [show (n:ℝ)/Tilt.size n*(Tilt.size n*small a n)=(n:ℝ)*small a n by field_simp [(size_pos hn).ne']]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hc:=one_le_cosh (source a n)
  have hl:=log_le_sub_one_of_pos (cosh_pos (source a n))
  unfold small;nlinarith only [hl,cosh_sq_sub_sinh_sq (source a n),mul_nonneg (sub_nonneg.mpr hc) (cosh_pos (source a n)).le]

lemma logBounds {s u:ℝ} (hs:0≤s) (hu:0≤u) (hu':u≤1) :
    s/(1+s)*u≤log (1+s*u) ∧ log (1+s*u)≤s*u := by
  have hsu:0≤s*u:=mul_nonneg hs hu
  have h1:0<1+s*u:=by linarith
  have h2:0<1+s:=by linarith
  have h3:1+s*u≤1+s:=by nlinarith only [mul_le_mul_of_nonneg_left hu' hs]
  have H:=one_sub_inv_le_log_of_pos h1
  constructor
  · apply le_trans _ H
    calc s/(1+s)*u=(s*u)/(1+s) := by ring
         _≤(s*u)/(1+s*u) := div_le_div_of_nonneg_left hsu h1 h3
         _=1-(1+s*u)⁻¹ := by field_simp;ring
  · linarith only [log_le_sub_one_of_pos h1]

lemma pair_log_squeeze {n:ℕ} (k:ℕ) {s:ℝ} (hs:0≤s) (x:Vec n) :
    s/(1+s)*pairObs k x≤productLog k s x ∧ productLog k s x≤s*pairObs k x := by
  simp only [pairObs,productLog,pairSum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>(logBounds hs (h_bounds _).1.le (h_bounds _).2).1,
    Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>(logBounds hs (h_bounds _).1.le (h_bounds _).2).2⟩

lemma log_shapeN {n:ℕ} (k:ℕ) (a:ℝ) (x:Vec n) :
    log (shapeN k a x)= -(n:ℝ)*log (cosh (source a n))-productLog k (small a n) x := by
  have hp (i j:Fin n):0<1+sinh (source a n)^2*(point k x i j)^2 := by positivity
  have h₁ (i:Fin n): 0<∏j∈Finset.univ.filter (i<·),(1+sinh (source a n)^2*(point k x i j)^2)⁻¹ := Finset.prod_pos fun j _=>inv_pos.mpr (hp i j)
  unfold shapeN shape pairProd;dsimp only
  rw [log_mul (by positivity) (Finset.prod_pos (fun i _=>h₁ i)).ne',log_pow,log_inv,log_prod (fun i _=>(h₁ i).ne')]
  simp_rw [log_prod (fun j _=>inv_ne_zero (hp _ j).ne'),log_inv,Finset.sum_neg_distrib]
  simp [productLog,pairSum,small,point,h,inv_pow];ring

lemma shapeN_bound {n:ℕ} (k:ℕ) (a:ℝ) (x:Vec n) : 0<shapeN k a x ∧ shapeN k a x≤1 := by
  have hp (i j:Fin n):0<1+sinh (source a n)^2*(point k x i j)^2 := by positivity
  unfold shapeN shape pairProd;dsimp only
  constructor
  · exact mul_pos (by positivity) (Finset.prod_pos fun i _=>Finset.prod_pos fun j _=>inv_pos.mpr (hp i j))
  · apply mul_le_one₀ (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_cosh _))) (by positivity)
    apply Finset.prod_le_one₀ (fun i _=>Finset.prod_nonneg (fun j _=>(inv_pos.mpr (hp i j)).le))
    exact fun i _=>Finset.prod_le_one₀ (fun j _=>(inv_pos.mpr (hp i j)).le) (fun j _=>inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))))

theorem integrand_limit {k:ℕ} (hk:0<k) (a:ℝ) :
    Tendsto (fun z:Config=>shapeN k a z.2) (typical k hk) (𝓝 (exp (-(a^2)*(2*v k 0)))) := by
  have r:=rank_tendsto hk
  have h1:=(size_small a).comp r;have h2:=typical_pair hk
  have hU:Tendsto (fun z:Config=>small a z.1*pairObs k z.2) (typical k hk) (𝓝 (a^2*(2*v k 0))) := by
    apply (h1.mul h2).congr'
    filter_upwards [r.eventually (eventually_gt_atTop (0:ℕ))] with z hz
    dsimp [scaledPair];field_simp [(size_pos hz).ne']
  have ht:=(small_zero a).comp r
  have hL:=hU.div ((tendsto_const_nhds (x:=(1:ℝ))).add ht) (by norm_num)
  rw [add_zero,div_one] at hL
  have hpl:Tendsto (fun z:Config=>productLog k (small a z.1) z.2) (typical k hk) (𝓝 (a^2*(2*v k 0))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hL hU
    · intro z;exact (show small a z.1*pairObs k z.2/(1+small a z.1)=small a z.1/(1+small a z.1)*pairObs k z.2 by ring).le.trans (pair_log_squeeze k (sq_nonneg _) z.2).1
    · exact fun z=>(pair_log_squeeze k (sq_nonneg _) z.2).2
  have H:=(((diagonal_log_zero a).comp r).neg.sub hpl)
  simp only [neg_zero,zero_sub] at H
  have H':=continuous_exp.continuousAt.tendsto.comp H
  rw [neg_mul];apply H'.congr';filter_upwards with z
  change exp (-((z.1:ℝ)*log (cosh (source a z.1)))-productLog k (small a z.1) z.2)=_
  rw [←neg_mul,←log_shapeN,exp_log (shapeN_bound k a z.2).1]
end AdS4CFT3.MassGas.Fluctuation

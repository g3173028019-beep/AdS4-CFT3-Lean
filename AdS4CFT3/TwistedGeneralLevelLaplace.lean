import AdS4CFT3.TwistedGeneralLevelExpCloud
import AdS4CFT3.TwistedVacuumLaplaceLaw
/-! Fixed-level two-scale microscopic Laplace law at sharp cutoff. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Filter Real Set MeasureTheory
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
set_option maxHeartbeats 520000
def levelClippedLap {N:ℕ}(K:ℕ)(w:Point N)(f:ℝ→ℝ)(a d:ℝ):ℝ:=levelPositionForm K w (fun s=>exp (-a*max d s)) f
theorem level_finite_layer {N:ℕ}(K:ℕ)(w:Point N)(f:ℝ→ℝ){a:ℝ}(ap:0<a)(d:ℝ):
    IntegrableOn (fun t=>a*exp (-a*t)*levelNeighborCount K w f t) (Ioi d) ∧
    (∫t in Ioi d,a*exp (-a*t)*levelNeighborCount K w f t)=levelClippedLap K w f a d:=by
  let s:=fun i j:Fin N=>|rpart w i-rpart w j|;let x:=levelRadialX K w
  let F:=fun t:ℝ=>∑i,∑j,f (x i)*dampLayer a (s i j) t
  have Fi(i j:Fin N):IntegrableOn (fun t=>f (x i)*dampLayer a (s i j) t) (Ioi d):=((layer_atom ap d _).1).const_mul _
  have eq:(fun t=>a*exp (-a*t)*levelNeighborCount K w f t)=fun t=>F t/levelScaleV K N:=by
    funext t;change a*exp (-a*t)*((∑i,∑j,f (x i)*(if s i j≤t then 1 else 0))/levelScaleV K N)=_
    rw [←mul_div_assoc];congr 1;unfold F dampLayer;rw [mul_sum];apply sum_congr rfl;intro i _;rw [mul_sum];apply sum_congr rfl;intros;ring
  rw [eq];refine ⟨(integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>Fi i j))).div_const (levelScaleV K N),?_⟩
  unfold F;rw [integral_div,integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>Fi i j))]
  simp_rw [integral_finsetSum _ (fun j _=>Fi _ j),integral_const_mul,(layer_atom ap d _).2];rfl
theorem level_neighbor_exp_dom {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(np:0<N)(f:ℝ→ℝ)(fb:∀x,f x∈Set.Icc 0 1){a:ℝ}(ap:0<a)(t:ℝ):
    0≤levelNeighborCount K w f t ∧ levelNeighborCount K w f t≤exp (a*t)*levelCloudBound K a:=by
  let s:=fun i j:Fin N=>|rpart w i-rpart w j|
  have p(i j:Fin N):0≤f (levelRadialX K w i)*(if s i j≤t then (1:ℝ) else 0) ∧
      f (levelRadialX K w i)*(if s i j≤t then (1:ℝ) else 0)≤exp (a*t)*exp (-a*(s i j)):=by
    split_ifs with h
    · rw [mul_one,←exp_add];exact ⟨(fb _).1,(fb _).2.trans (one_le_exp (by nlinarith only [mul_nonneg ap.le (sub_nonneg.mpr h)]))⟩
    · rw [mul_zero];exact ⟨le_rfl,(mul_pos (exp_pos _) (exp_pos _)).le⟩
  refine ⟨div_nonneg (sum_nonneg fun i _=>sum_nonneg fun j _=>(p i j).1) (by unfold levelWidth;positivity),?_⟩
  have h:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>(p i j).2))
  simp only [←mul_sum] at h
  have H:=div_le_div_of_nonneg_right h (show 0≤levelScaleV K N by unfold levelScaleV levelWidth;positivity)
  rw [mul_div_assoc] at H
  have eq:levelNeighborCount K w f t=(∑i,f (levelRadialX K w i)*(∑j,if s i j≤t then (1:ℝ) else 0))/levelScaleV K N:=by
    change (∑i,∑j,f (levelRadialX K w i)*(if s i j≤t then (1:ℝ) else 0))/levelScaleV K N=_;simp_rw [Finset.mul_sum]
  rw [eq];exact H.trans (mul_le_mul_of_nonneg_left (level_actual_exp_bound kp S np ap) (exp_pos _).le)
def levelCutLap {N:ℕ}(K:ℕ)(w:Point N)(f:ℝ→ℝ)(a d:ℝ):ℝ:=levelLocalPairForm K w f (fun s=>if d≤s then exp (-a*s) else 0)
def levelOpenLap {N:ℕ}(K:ℕ)(w:Point N)(f:ℝ→ℝ)(a d:ℝ):ℝ:=levelLocalPairForm K w f (fun s=>if d<s then exp (-a*s) else 0)
theorem level_clipped_laplace_limit (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N))(f:ℝ→ℝ)(fc:Continuous f)(fb:∀x,f x∈Set.Icc 0 1){a d:ℝ}(ap:0<a)(dp:0<d):
    Tendsto (fun N=>levelClippedLap K (w N) f a d) atTop (𝓝 ((2*rho0*uniformAverage f)*((d+1/a)*exp (-a*d)))):=by
  let μ:=volume.restrict (Ioi d);let C:=2*rho0*uniformAverage f
  let Fn:=fun N t=>a*exp (-a*t)*levelNeighborCount K (w N) f t
  let G:=fun t:ℝ=>C*(a*exp (-a*t)*t)
  let H:=fun t:ℝ=>(a*levelCloudBound K (a/2))*exp (-(a/2)*t)
  have hp:0<a/2:=by positivity
  have me:∀ᶠ N:ℕ in atTop,AEStronglyMeasurable (Fn N) μ:=.of_forall (fun N=>(level_finite_layer K (w N) f ap d).1.aestronglyMeasurable)
  have ine:∀ᶠ N:ℕ in atTop,∀ᵐ t:ℝ ∂μ,‖Fn N t‖≤H t:=by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N np
    apply Filter.Eventually.of_forall;intro t;have h:=level_neighbor_exp_dom kp (S N) np f fb hp t
    have pos:0≤Fn N t:=mul_nonneg (mul_pos ap (exp_pos _)).le h.1
    rw [Real.norm_eq_abs,abs_of_nonneg pos]
    apply (mul_le_mul_of_nonneg_left h.2 (mul_pos ap (exp_pos _)).le).trans_eq
    unfold H
    rw [show a*exp (-a*t)*(exp (a/2*t)*levelCloudBound K (a/2))=(a*levelCloudBound K (a/2))*(exp (-a*t)*exp (a/2*t)) by ring,←exp_add]
    congr 2 <;>ring
  have lim:∀ᵐ t:ℝ ∂μ,Tendsto (fun N=>Fn N t) atTop (𝓝 (G t)):=by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi d) measurableSet_Ioi] with t ht
    have L:=level_all_neighbor_tests K kp w S f fc fb (dp.trans ht)
    have e:a*exp (-a*t)*(2*t*rho0*uniformAverage f)=G t:=by dsimp [G,C];ring
    rw [←e];exact L.const_mul _
  have j:=tendsto_integral_filter_of_dominated_convergence (μ:=μ) H me ine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp) d).const_mul _) lim
  have fni(N:ℕ):(∫t,Fn N t ∂μ)=levelClippedLap K (w N) f a d:=(level_finite_layer K _ _ ap d).2
  have gi:(∫t,G t ∂μ)=C*((d+1/a)*exp (-a*d)):=by unfold G μ;rw [integral_const_mul,exponential_linear_moment ap dp.le]
  simpa only [fni,gi] using j
theorem level_open_from_clipped {N:ℕ}(K:ℕ)(w:Point N)(f:ℝ→ℝ)(a d:ℝ):
    levelOpenLap K w f a d=levelClippedLap K w f a d-exp (-a*d)*levelNeighborCount K w f d:=by
  let ν:=levelLocalPairForm K w f
  have eq:(fun s:ℝ=>if d<s then exp (-a*s) else 0)=(fun s=>exp (-a*max d s))-exp (-a*d) • (fun s=>if s≤d then (1:ℝ) else 0):=by
    funext s;by_cases h:d<s
    · simp [h,not_le.mpr h,max_eq_right h.le]
    · simp [h,le_of_not_gt h,max_eq_left (le_of_not_gt h)]
  change ν (fun s=>if d<s then exp (-a*s) else 0)=ν (fun s=>exp (-a*max d s))-exp (-a*d)*ν (fun s=>if s≤d then 1 else 0)
  rw [eq,map_sub,map_smul];rfl
theorem level_open_laplace_limit (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N))(f:ℝ→ℝ)(fc:Continuous f)(fb:∀x,f x∈Set.Icc 0 1){a d:ℝ}(ap:0<a)(dp:0<d):
    Tendsto (fun N=>levelOpenLap K (w N) f a d) atTop (𝓝 ((2*rho0*uniformAverage f/a)*exp (-a*d))):=by
  have e:=(level_clipped_laplace_limit K kp w S f fc fb ap dp).sub ((level_all_neighbor_tests K kp w S f fc fb dp).const_mul (exp (-a*d)))
  have id:(2*rho0*uniformAverage f)*((d+1/a)*exp (-a*d))-exp (-a*d)*(2*d*rho0*uniformAverage f)=(2*rho0*uniformAverage f/a)*exp (-a*d):=by ring
  rw [id] at e;simpa only [level_open_from_clipped] using e
theorem level_cutoff_laplace_limit (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N))(f:ℝ→ℝ)(fc:Continuous f)(fb:∀x,f x∈Set.Icc 0 1){a d:ℝ}(ap:0<a)(dp:0<d):
    Tendsto (fun N=>levelCutLap K (w N) f a d) atTop (𝓝 ((2*rho0*uniformAverage f/a)*exp (-a*d))):=by
  let c:=2*rho0*uniformAverage f/a
  let V:=fun t:ℝ=>c*exp (-a*t)
  have cont:Continuous V:=by unfold V;fun_prop
  rw [Metric.tendsto_nhds];intro ε ep;have he:0<ε/3:=by positivity
  have hcont:=Metric.tendsto_nhds.mp ((cont.continuousAt (x:=d)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio d))) (ε/3) he
  obtain ⟨t,small,t0,td⟩:=(hcont.and (((eventually_gt_nhds dp).filter_mono (nhdsWithin_le_nhds (s:=Iio d))).and self_mem_nhdsWithin)).exists
  have lo:=level_open_laplace_limit K kp w S f fc fb ap dp;have hi:=level_open_laplace_limit K kp w S f fc fb ap t0
  filter_upwards [Metric.tendsto_nhds.mp lo (ε/3) he,Metric.tendsto_nhds.mp hi (ε/3) he] with N l h
  have fp:=fun x=>(fb x).1
  have b1:levelOpenLap K (w N) f a d≤levelCutLap K (w N) f a d:=by
    unfold levelOpenLap levelCutLap;apply level_localPairForm_mono K _ _ fp;intro s _;by_cases k:d<s
    · simp [k,k.le]
    · simp only [if_neg k];split <;>positivity
  have b2:levelCutLap K (w N) f a d≤levelOpenLap K (w N) f a t:=by
    unfold levelCutLap levelOpenLap;apply level_localPairForm_mono K _ _ fp;intro s _;by_cases k:d≤s
    · simp [k,lt_of_lt_of_le td k]
    · simp only [if_neg k];split <;>positivity
  rw [Real.dist_eq,abs_lt] at small h l ⊢
  change _<V t-V d ∧ _ at small
  change _<levelOpenLap K (w N) f a t-V t ∧ _ at h;change _<levelOpenLap K (w N) f a d-V d ∧ _ at l
  change -(ε)<levelCutLap K (w N) f a d-V d ∧ levelCutLap K (w N) f a d-V d<ε
  constructor <;>linarith only [b1,b2,l.1,l.2,h.1,h.2,small.1,small.2,ep]

#print axioms level_cutoff_laplace_limit
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

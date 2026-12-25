import AdS4CFT3.TwistedVacuumLaplaceLayers
/-! # Macroscopic position × microscopic Laplace law at a sharp radial cutoff
The Laplace transform of the genuine neighbor distribution is computed
with an integrable rank-independent envelope. No density ansatz or
differentiation of the limiting microscopic measure is needed. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Filter Real Set MeasureTheory
open scoped Topology
set_option maxHeartbeats 520000
open AdS4CFT3.TwistedContinuumCertificate
def cutLap {N:ℕ}(w:Point N)(f:ℝ→ℝ)(a d:ℝ):ℝ:=localPairForm w f (fun s=>if d≤s then exp (-a*s) else 0)
def openLap {N:ℕ}(w:Point N)(f:ℝ→ℝ)(a d:ℝ):ℝ:=localPairForm w f (fun s=>if d<s then exp (-a*s) else 0)
theorem clipped_laplace_limit (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))(f:ℝ→ℝ)(fc:Continuous f)(fb:∀x,f x∈Set.Icc 0 1){a d:ℝ}(ap:0<a)(dp:0<d):
    Tendsto (fun N=>clippedLap (w N) f a d) atTop (𝓝 ((2*rho0*uniformAverage f)*((d+1/a)*exp (-a*d)))):=by
  let μ:=volume.restrict (Ioi d);let C:=2*rho0*uniformAverage f
  let Fn:=fun N t=>a*exp (-a*t)*neighborCount (w N) f t
  let G:=fun t:ℝ=>C*(a*exp (-a*t)*t)
  let H:=fun t:ℝ=>(a*cloudBound (a/2))*exp (-(a/2)*t)
  have hp:0<a/2:=by positivity
  have me:∀ᶠ N:ℕ in atTop,AEStronglyMeasurable (Fn N) μ:=.of_forall (fun N=>(finite_layer (w N) f ap d).1.aestronglyMeasurable)
  have ine:∀ᶠ N:ℕ in atTop,∀ᵐ t:ℝ ∂μ,‖Fn N t‖≤H t:=by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N np
    apply Filter.Eventually.of_forall;intro t;have h:=neighbor_exp_dom (S N) np f fb hp t
    have pos:0≤Fn N t:=mul_nonneg (mul_pos ap (exp_pos _)).le h.1
    rw [Real.norm_eq_abs,abs_of_nonneg pos]
    apply (mul_le_mul_of_nonneg_left h.2 (mul_pos ap (exp_pos _)).le).trans_eq
    unfold H
    rw [show a*exp (-a*t)*(exp (a/2*t)*cloudBound (a/2))=(a*cloudBound (a/2))*(exp (-a*t)*exp (a/2*t)) by ring,←exp_add]
    congr 2 <;>ring
  have lim:∀ᵐ t:ℝ ∂μ,Tendsto (fun N=>Fn N t) atTop (𝓝 (G t)):=by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi d) measurableSet_Ioi] with t ht
    have L:=all_neighbor_tests w S f fc fb (dp.trans ht)
    have e:a*exp (-a*t)*(2*t*rho0*uniformAverage f)=G t:=by dsimp [G,C];ring
    rw [←e];exact L.const_mul _
  have j:=tendsto_integral_filter_of_dominated_convergence (μ:=μ) H me ine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp) d).const_mul _) lim
  have fni(N:ℕ):(∫t,Fn N t ∂μ)=clippedLap (w N) f a d:=(finite_layer _ _ ap d).2
  have gi:(∫t,G t ∂μ)=C*((d+1/a)*exp (-a*d)):=by unfold G μ;rw [integral_const_mul,exponential_linear_moment ap dp.le]
  simpa only [fni,gi] using j
theorem open_from_clipped {N:ℕ}(w:Point N)(f:ℝ→ℝ)(a d:ℝ):
    openLap w f a d=clippedLap w f a d-exp (-a*d)*neighborCount w f d:=by
  let ν:=localPairForm w f
  have eq:(fun s:ℝ=>if d<s then exp (-a*s) else 0)=(fun s=>exp (-a*max d s))-exp (-a*d) • (fun s=>if s≤d then (1:ℝ) else 0):=by
    funext s;by_cases h:d<s
    · simp [h,not_le.mpr h,max_eq_right h.le]
    · simp [h,le_of_not_gt h,max_eq_left (le_of_not_gt h)]
  change ν (fun s=>if d<s then exp (-a*s) else 0)=ν (fun s=>exp (-a*max d s))-exp (-a*d)*ν (fun s=>if s≤d then 1 else 0)
  rw [eq,map_sub,map_smul];rfl
theorem open_laplace_limit (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))(f:ℝ→ℝ)(fc:Continuous f)(fb:∀x,f x∈Set.Icc 0 1){a d:ℝ}(ap:0<a)(dp:0<d):
    Tendsto (fun N=>openLap (w N) f a d) atTop (𝓝 ((2*rho0*uniformAverage f/a)*exp (-a*d))):=by
  have e:=(clipped_laplace_limit w S f fc fb ap dp).sub ((all_neighbor_tests w S f fc fb dp).const_mul (exp (-a*d)))
  have id:(2*rho0*uniformAverage f)*((d+1/a)*exp (-a*d))-exp (-a*d)*(2*d*rho0*uniformAverage f)=(2*rho0*uniformAverage f/a)*exp (-a*d):=by ring
  rw [id] at e;simpa only [open_from_clipped] using e
theorem cutoff_laplace_limit (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))(f:ℝ→ℝ)(fc:Continuous f)(fb:∀x,f x∈Set.Icc 0 1){a d:ℝ}(ap:0<a)(dp:0<d):
    Tendsto (fun N=>cutLap (w N) f a d) atTop (𝓝 ((2*rho0*uniformAverage f/a)*exp (-a*d))):=by
  let c:=2*rho0*uniformAverage f/a
  let V:=fun t:ℝ=>c*exp (-a*t)
  have cont:Continuous V:=by unfold V;fun_prop
  rw [Metric.tendsto_nhds];intro ε ep;have he:0<ε/3:=by positivity
  have hcont:=Metric.tendsto_nhds.mp ((cont.continuousAt (x:=d)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio d))) (ε/3) he
  obtain ⟨t,small,t0,td⟩:=(hcont.and (((eventually_gt_nhds dp).filter_mono (nhdsWithin_le_nhds (s:=Iio d))).and self_mem_nhdsWithin)).exists
  have lo:=open_laplace_limit w S f fc fb ap dp;have hi:=open_laplace_limit w S f fc fb ap t0
  filter_upwards [Metric.tendsto_nhds.mp lo (ε/3) he,Metric.tendsto_nhds.mp hi (ε/3) he] with N l h
  have fp:=fun x=>(fb x).1
  have b1:openLap (w N) f a d≤cutLap (w N) f a d:=by
    unfold openLap cutLap;apply localPairForm_mono _ _ fp;intro s _;by_cases k:d<s
    · simp [k,k.le]
    · simp only [if_neg k];split <;>positivity
  have b2:cutLap (w N) f a d≤openLap (w N) f a t:=by
    unfold cutLap openLap;apply localPairForm_mono _ _ fp;intro s _;by_cases k:d≤s
    · simp [k,lt_of_lt_of_le td k]
    · simp only [if_neg k];split <;>positivity
  rw [Real.dist_eq,abs_lt] at small h l ⊢
  change _<V t-V d ∧ _ at small
  change _<openLap (w N) f a t-V t ∧ _ at h;change _<openLap (w N) f a d-V d ∧ _ at l
  change -(ε)<cutLap (w N) f a d-V d ∧ cutLap (w N) f a d-V d<ε
  constructor <;>linarith only [b1,b2,l.1,l.2,h.1,h.2,small.1,small.2,ep]
#print axioms cutoff_laplace_limit
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy


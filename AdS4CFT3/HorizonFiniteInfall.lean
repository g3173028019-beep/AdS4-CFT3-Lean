import AdS4CFT3.HorizonShearUV
import AdS4CFT3.HorizonPoleSkipping
/-! # Positive-frequency infalling choice away from the exceptional surface
Bounded EF amplitude and first derivative suffice; no formal Frobenius
series is assumed. This includes every C²-regular EF solution. -/
noncomputable section
open Filter Real Set
open scoped Topology
namespace AdS4CFT3.Planar.Hor.Infall
open Master Incoming OddK SoundK
structure FiniteEF(K s:ℝ)(Y P C:ℝ→ℝ):Prop extends Equation K s Y P C where
 finite:∃N:ℝ,0≤N ∧ ∀ᶠ u in 𝓝[<](1:ℝ),‖Y u‖≤N ∧ ‖P u‖≤N
lemma regular_finite{K s:ℝ}{Y P C:ℝ→ℝ}(h:Regular K s Y P C):FiniteEF K s Y P C:=by
  let N:=‖Y 1‖+‖P 1‖+1
  have a:‖Y 1‖<N:=by unfold N;linarith [norm_nonneg (P 1)]
  have b:‖P 1‖<N:=by unfold N;linarith [norm_nonneg (Y 1)]
  refine ⟨h.toEquation,N,by unfold N;positivity,?_⟩
  filter_upwards[h.y1.norm.eventually (gt_mem_nhds a),h.p1.norm.eventually (gt_mem_nhds b)] with u hu qu using ⟨hu.le,qu.le⟩
lemma sound_finite{s k:ℝ}(hs:1≤s)(hk:allowed k):FiniteEF k s (sound s k) (soundP s k) (soundB s k):=by
  let N:=‖Darboux.x s k‖*((‖k‖+3)*(7*‖Z s k‖)+3*‖Z s k‖)
  have nn:0≤N:=by unfold N;positivity
  let F:= -(s+Darboux.special k)*Darboux.delta k
  have l:‖F‖<‖F‖+1+N:=by linarith
  refine ⟨equation hs hk,‖F‖+1+N,by positivity,?_⟩
  filter_upwards[(sound_limit hs hk).norm.eventually (gt_mem_nhds l),left_dom] with u h hu
  refine ⟨h.le,?_⟩;apply le_trans (b:=N) _ (by linarith [norm_nonneg F])
  have ul:‖u‖≤1:=by rw[Real.norm_of_nonneg hu.1.le];exact hu.2.le
  have dl:‖den k u‖≤‖k‖+3:=by
    apply (norm_add_le k (3*u)).trans;rw[norm_mul,show ‖(3:ℝ)‖=3 by norm_num];linarith
  have mp:=mom_bound hs hk (show u∈Ico (0:ℝ) 1 from ⟨hu.1.le,hu.2⟩)
  have fp:=field_bound hs hk (show u∈Icc (0:ℝ) 1 from ⟨hu.1.le,hu.2.le⟩)
  unfold soundP Darboux.one N;rw[norm_mul];apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sub_le ..).trans;rw[norm_mul,norm_mul]
  have h3:‖(3:ℝ)‖=3:=by norm_num
  rw[h3];exact add_le_add (mul_le_mul dl mp (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left fp (by norm_num))
theorem unique{K s:ℝ}{Y P C Z Q E:ℝ→ℝ}(ks:K< -3)(hs:0<s)
 (h:FiniteEF K s Y P C)(z:FiniteEF K s Z Q E){u:ℝ}(hu:u∈Ico (0:ℝ) 1):wr Y P Z Q u=0:=by
  obtain ⟨N,np,nb⟩:=h.finite;obtain ⟨M,mp,mb⟩:=z.finite
  have e:IsBoundedUnder (·≤·) (𝓝[<](1:ℝ)) (norm ∘ wr Y P Z Q):=by
    apply isBoundedUnder_of_eventually_le (a:=N*M+M*N)
    filter_upwards[nb,mb] with t ht qt;change ‖P t*Z t-Q t*Y t‖≤_
    apply (norm_sub_le ..).trans;rw[norm_mul,norm_mul]
    exact add_le_add (mul_le_mul ht.2 qt.1 (norm_nonneg _) np) (mul_le_mul qt.2 ht.1 (norm_nonneg _) mp)
  have d(x:ℝ)(hx:x∈Ico (0:ℝ) 1):den K x≠0:=by unfold den;linarith [hx.2]
  have den0:den K 1≠0:=by unfold den;linarith
  have c:ContinuousAt (fun u=>ff u/(den K u)^2) 1:=by
    have f:Continuous ff:=by unfold ff;fun_prop
    have g:Continuous (fun u=>den K u^2):=by unfold den;fun_prop
    exact f.continuousAt.div g.continuousAt (pow_ne_zero 2 den0)
  have zero:Tendsto (fun u=>ff u/(den K u)^2) (𝓝[<]1) (𝓝 0):=by simpa [ff] using c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  exact wronskian_zero hs h.toEquation z.toEquation d (zero.zero_mul_isBoundedUnder_le e) hu
theorem uv_projective{s k:ℝ}{Y P C:ℝ→ℝ}(hs:1≤s)(hk:allowed k)(ks:k< -3)(h:FiniteEF k s Y P C):
 P 0*A s k=B s k*Y 0:=sub_eq_zero.mp (unique ks (by linarith) h (sound_finite hs hk) (by norm_num))
end AdS4CFT3.Planar.Hor.Infall

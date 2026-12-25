import AdS4CFT3.TwistedVacuumProbeArray
import AdS4CFT3.TwistedVacuumSamplingGap
/-! # Uniform positive microscopic-probe coefficient on compact angular bands
The probe is subtracted also on cross-bin pairs. Clearance is required
only for the tagged particle; the other particle may be anywhere in the
open physical chamber. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real Set Filter
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
def probeStiff (R η:ℝ):ℝ:=2*Real.sin η/(Real.cosh R)^2
theorem probeStiff_pos {R η:ℝ}(ep:0<η)(eb:η≤Real.pi/2):0<probeStiff R η:=by unfold probeStiff;exact div_pos (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi ep (by linarith [Real.pi_pos]))) (sq_pos_of_pos (Real.cosh_pos R))
theorem probe_floor {t R a η:ℝ}(ht:t∈Set.Icc 0 R)(ep:0<η)(ac:|a|≤Real.pi/2-η):probeStiff R η≤pureK t a:=by
  have hq:angle a:=by have h:=abs_le.mp ac;constructor <;>linarith [h.1,h.2]
  have eb:η≤Real.pi/2:=by linarith [abs_nonneg a]
  have co:Real.sin η≤Real.cos a:=by
    have h:=Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg a) (by linarith [Real.pi_pos]:Real.pi/2-η≤Real.pi) ac
    rwa [Real.cos_pi_div_two_sub,Real.cos_abs] at h
  have b:Real.cosh t≤Real.cosh R:=Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg ht.1,abs_of_nonneg (ht.1.trans ht.2)];exact ht.2)
  have s:0≤Real.sin η:=Real.sin_nonneg_of_mem_Icc ⟨ep.le,by linarith [Real.pi_pos]⟩
  have d:delta t a≤Real.cosh R^2:=by unfold delta;nlinarith [sq_nonneg (Real.sin a),mul_nonneg (sub_nonneg.mpr b) (add_nonneg (Real.cosh_pos R).le (Real.cosh_pos t).le)]
  have h:2*Real.sin η≤2*Real.cosh t*Real.cos a:=by nlinarith [mul_nonneg (sub_nonneg.mpr (Real.one_le_cosh t)) (Real.cos_pos_of_mem_Ioo hq).le]
  unfold probeStiff pureK;apply (div_le_div_iff₀ (sq_pos_of_pos (Real.cosh_pos R)) (delta_pos t hq)).mpr
  exact (mul_le_mul_of_nonneg_left d (by positivity)).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
theorem shrink_mass {p τ:ℝ}(bp:|p|≤Real.pi/4)(t0:0≤τ)(t1:τ<1):
    angle (2*(τ*p)) ∧ m (2*p)≤pairMass (2*(τ*p)):=by
  have b:|τ*p|<Real.pi/4:=by rw [abs_mul,abs_of_nonneg t0];apply (mul_le_mul_of_nonneg_left bp t0).trans_lt;nlinarith [mul_pos (sub_pos.mpr t1) Real.pi_pos]
  have z:=abs_lt.mp b;have ha:angle (2*(τ*p)):=⟨by linarith [z.1],by linarith [z.2]⟩
  refine ⟨ha,?_⟩;rw [pair_mass_exact ha];unfold m
  have sq:τ^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr t1.le) (show 0≤1+τ by linarith)]
  have bb:=mul_le_mul_of_nonneg_right sq (sq_nonneg p);apply mul_le_mul_of_nonneg_left _ (by positivity);nlinarith
theorem closed_probe_bound {N M:ℕ}{w:Point N}(S:State 1 w)(q:Fin N→Option (Fin M))(u β g:Fin M→ℝ)(B:Fin N→ℝ)
    {W T R η:ℝ}(wp:0≤W)(rp:0<R)(big:R≤T)(ep:0<η)(eb:η≤Real.pi/2)
    (gb:∀k,g k∈Set.Icc 0 1)(bp:∀i,|B i|≤Real.pi/4)(bq:∀k,|β k|≤Real.pi/4)(compact:∀k,0<g k→|β k|≤Real.pi/4-η)
    (cell:∀k,∀i∈binFiber q (some k),rpart w i∈Set.Icc (u k) (u k+W))(vals:∀k,∀i∈binFiber q (some k),B i=β k):
    (∑i,rpart w i*B i)+(∑k:Fin M,cellRef (binFiber q (some k)) W T*(2*m (2*β k)-tailErr T))/2+
    probeStiff R η/2*(probeRaw q g (rpart w) R-probeRef q g W T R)≤yangYang (rpart w) (apart w):=by
  let C:=∑i,rpart w i*B i;let K:=probeStiff R η
  let Z:=∑k:Fin M,cellRef (binFiber q (some k)) W T*(2*m (2*β k)-tailErr T)
  let D:=probeRaw q g (rpart w) R-probeRef q g W T R
  have kp:0<K:=probeStiff_pos ep eb
  have run(τ:ℝ)(t0:0≤τ)(t1:τ<1):τ*C+Z/2+K/2*D≤yangYang (rpart w) (apart w):=by
    let a:=fun i=>τ*B i;let v:=fun k=>τ*β k
    have shr(y:ℝ):|τ*y|≤|y|:=by rw [abs_mul,abs_of_nonneg t0];exact (mul_le_mul_of_nonneg_right t1.le (abs_nonneg y)).trans_eq (one_mul _)
    have ok:allowed a:=by intro i;have q:=(shrink_mass (bp i) t0 t1).1;constructor <;>dsimp [a] <;>linarith [q.1,q.2]
    have maxrow(i j:Fin N)(t:ℝ)(ht:t∈Set.Icc 0 R):K*taggedWeight q g i≤pureK t (a i+a j):=by
      cases hi:q i with
      |none=>simp [taggedWeight,hi,(pure_pos t (allowed_pair ok i j)).le]
      |some k=>
        have hk:i∈binFiber q (some k):=mem_filter.mpr ⟨mem_univ _,hi⟩
        rw [tagged_mem q g k hk]
        rcases (gb k).1.eq_or_lt with z|gk
        · rw [←z,mul_zero];exact (pure_pos _ (allowed_pair ok i j)).le
        have ap:|a i|≤Real.pi/4-η:=by dsimp [a];rw [vals k i hk];exact (shr _).trans (compact k gk)
        have bp':|a j|≤Real.pi/4:=(shr _).trans (bp j)
        apply (mul_le_mul_of_nonneg_left (gb k).2 kp.le).trans;rw [mul_one]
        exact probe_floor ht ep ((abs_add_le ..).trans (by linarith))
    have md(k:Fin M)(t:ℝ)(ht:t∈Set.Icc 0 R):K*g k≤pureK t (2*v k):=by
      rcases (gb k).1.eq_or_lt with z|gk
      · rw [←z,mul_zero];exact (pure_pos _ (shrink_mass (bq k) t0 t1).1).le
      have b:|v k|≤Real.pi/4-η:=(shr _).trans (compact k gk)
      apply (mul_le_mul_of_nonneg_left (gb k).2 kp.le).trans;rw [mul_one]
      apply probe_floor ht ep;rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith
    have mass(k:Fin M):cellRef (binFiber q (some k)) W T*(2*m (2*β k)-tailErr T)≤cellRef (binFiber q (some k)) W T*(2*pairMass (2*v k)-tailErr T):=by
      apply mul_le_mul_of_nonneg_left (by linarith [(shrink_mass (bq k) t0 t1).2]) (div_nonneg (sq_nonneg _) (by linarith))
    have H:=raw_probe_excess (rpart w) a q u g v wp rp big ok (fun k=>(shrink_mass (bq k) t0 t1).1) cell (fun k i h=>by dsimp [a,v];rw [vals k i h]) maxrow md
    have hsum: Z+K*D≤∑i,∑j,potential |rpart w i-rpart w j| (a i+a j):=(add_le_add (sum_le_sum (fun k _=>mass k)) le_rfl).trans H
    have e(i j):potential |rpart w i-rpart w j| (a i+a j)=vpair (rpart w) a i j:=by unfold vpair;rw [true_gap S]
    simp_rw [e] at hsum
    have cs:(∑i,rpart w i*a i)=τ*C:=by unfold a C;rw [mul_sum];apply sum_congr rfl;intro i _;ring
    have m:=saddle_max S ok;unfold yangYang at m;rw [cs] at m
    unfold yangYang;linarith
  have lim:Tendsto (fun τ:ℝ=>τ*C+Z/2+K/2*D) (𝓝[<]1) (𝓝 (C+Z/2+K/2*D)):=by
    simpa using ((((continuous_id.mul_const C).add_const (Z/2)).add_const (K/2*D)).continuousAt (x:=1)).tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono (nhdsWithin_le_nhds (s:=Iio 1))] with τ t1 t0
  exact run τ t0.le t1
#print axioms closed_probe_bound
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy


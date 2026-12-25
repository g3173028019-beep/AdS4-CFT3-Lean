import AdS4CFT3.TwistedGeneralLevelHandle
import AdS4CFT3.TwistedVacuumProbeControl
/-! The microscopic probe excess enters the exact general-level minimax. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real Set Filter
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
theorem level_closed_probe_bound {N M C:ℕ}(cp:0<C){w:Point N}(S:State (levelTime C cp) w)(q:Fin N→Option (Fin M))(u β g:Fin M→ℝ)(B:Fin N→ℝ)
    {W T R η:ℝ}(wp:0≤W)(rp:0<R)(big:R≤T)(ep:0<η)(eb:η≤Real.pi/2)
    (gb:∀k,g k∈Set.Icc 0 1)(bp:∀i,|B i|≤Real.pi/4)(bq:∀k,|β k|≤Real.pi/4)(compact:∀k,0<g k→|β k|≤Real.pi/4-η)
    (cell:∀k,∀i∈binFiber q (some k),rpart w i∈Set.Icc (u k) (u k+W))(vals:∀k,∀i∈binFiber q (some k),B i=β k):
    (C:ℝ)*(∑i,rpart w i*B i)+(∑k:Fin M,cellRef (binFiber q (some k)) W T*(2*m (2*β k)-tailErr T))/2+
    probeStiff R η/2*(probeRaw q g (rpart w) R-probeRef q g W T R)≤levelYang C (rpart w) (apart w):=by
  let C0:=∑i,rpart w i*B i;let K:=probeStiff R η
  let Z:=∑k:Fin M,cellRef (binFiber q (some k)) W T*(2*m (2*β k)-tailErr T)
  let D:=probeRaw q g (rpart w) R-probeRef q g W T R
  have kp:0<K:=probeStiff_pos ep eb
  have run(τ:ℝ)(t0:0≤τ)(t1:τ<1):(C:ℝ)*τ*C0+Z/2+K/2*D≤levelYang C (rpart w) (apart w):=by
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
    have e(i j):potential |rpart w i-rpart w j| (a i+a j)=vpair (rpart w) a i j:=by unfold vpair;rw [level_true_gap cp S]
    simp_rw [e] at hsum
    have cs:(∑i,rpart w i*a i)=τ*C0:=by unfold a C0;rw [mul_sum];apply sum_congr rfl;intro i _;ring
    have m:=level_saddle_max cp S ok;unfold levelYang at m;rw [cs] at m
    unfold levelYang;linarith
  have lim:Tendsto (fun τ:ℝ=>(C:ℝ)*τ*C0+Z/2+K/2*D) (𝓝[<]1) (𝓝 ((C:ℝ)*C0+Z/2+K/2*D)):=by
    simpa using (((((continuous_const.mul continuous_id).mul_const C0).add_const (Z/2)).add_const (K/2*D)).continuousAt (x:=1)).tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono (nhdsWithin_le_nhds (s:=Iio 1))] with τ t1 t0
  exact run τ t0.le t1

#print axioms level_closed_probe_bound
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

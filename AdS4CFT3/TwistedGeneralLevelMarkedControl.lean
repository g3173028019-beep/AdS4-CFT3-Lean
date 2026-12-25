import AdS4CFT3.TwistedGeneralLevelNeighbor
import AdS4CFT3.TwistedVacuumMarkedControl
/-! Actual general-level variation clearing marked angles, with all
unmarked finite Gram terms retained. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Filter Finset Real Set
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
theorem level_closed_marked_control {N M Lk:ℕ}(lp:0<Lk){w:Point N}(S:State (levelTime Lk lp) w)(U:Finset (Fin N))(q:Fin N→Option (Fin M))(c β:Fin M→ℝ)(B:Fin N→ℝ)
    {W T R:ℝ}(wp:0≤W)(tp:0<T)(rp:0<R)(hb:∀i,|B i|≤Real.pi/4)(hk:∀k,|β k|≤Real.pi/4)
    (fix:∀k,∀i∈binFiber q (some k),B i=β k)(bounds:∀k,∀i∈binFiber q (some k),rpart w i∈Set.Icc (c k) (c k+W)):
    let q':=eraseTags U q
    (Lk:ℝ)*(∑i,rpart w i*clearedAngle U B i)+(∑k:Fin M,cellRef (binFiber q' (some k)) W T*(2*m (2*β k)-tailErr T))/2+
    probeStiff R (Real.pi/4)/2*(∑i,∑j,markTerm U (rpart w) R i j)≤levelYang Lk (rpart w) (apart w):=by
  let q':=eraseTags U q;let r:=rpart w;let v:=clearedAngle U B;let J:=fun k:Fin M=>binFiber q' (some k)
  let C:=∑i,r i*v i;let Z:=fun k:Fin M=>cellRef (J k) W T*(2*m (2*β k)-tailErr T)
  let K:=probeStiff R (Real.pi/4);let P:=markTerm U r R;let D:=K/2*(∑i,∑j,P i j)
  have ok(i:Fin N):|v i|≤Real.pi/4:=by unfold v clearedAngle;split;rw [abs_zero];positivity;exact hb i
  have members(k:Fin M){i:Fin N}(h:i∈J k):i∈binFiber q (some k) ∧ i∉U:=by change i∈binFiber (eraseTags U q) _ at h;rw [erased_cell] at h;exact mem_sdiff.mp h
  have run(τ:ℝ)(lo:0≤τ)(hi:τ<1):(Lk:ℝ)*τ*C+(∑k,Z k)/2+D≤levelYang Lk r (apart w):=by
    let a:=fun i=>τ*v i
    have bound(i:Fin N):|a i|<Real.pi/4:=by dsimp [a];rw [abs_mul,abs_of_nonneg lo];apply (mul_le_mul_of_nonneg_left (ok i) lo).trans_lt;nlinarith [mul_pos (sub_pos.mpr hi) Real.pi_pos]
    have va:allowed a:=fun i=>abs_lt.mp (bound i)
    let A:=fun i j=>vpair r a i j;let F:=fun i j=>A i j-K*P i j
    have pos(i j:Fin N):0≤F i j:=by
      by_cases h:i∈U
      · have z:a i=0:=by simp [a,v,clearedAngle,h]
        change 0≤vpair (rpart w) a i j-K*markTerm U (rpart w) R i j
        rw [markTerm,if_pos h];unfold vpair;rw [level_true_gap lp S,z,zero_add];apply sub_nonneg.mpr
        exact probe_dominated rp.le (abs_nonneg _) (by have h:=abs_lt.mp (bound j);constructor <;>linarith [h.1,h.2,Real.pi_pos]) (fun t ht=>probe_floor ht (by positivity : 0<Real.pi/4) (by linarith [(bound j).le]))
      · change 0≤A i j-K*markTerm U r R i j;rw [markTerm,if_neg h,mul_zero,sub_zero];exact (potential_bounds _ (allowed_pair va i j)).1
    have cell(k:Fin M):Z k≤∑i∈J k,∑j∈J k,F i j:=by
      have d:0≤cellRef (J k) W T:=div_nonneg (sq_nonneg _) (by linarith)
      have h:=shrink_mass (hk k) lo hi
      have e:=cell_certificate (J k) r wp tp h.1 (fun i m=>bounds k i (members k m).1)
      have m:=mul_le_mul_of_nonneg_left (show 2*AdS4CFT3.TwistedContinuumCertificate.m (2*β k)-tailErr T≤2*pairMass (2*(τ*β k))-tailErr T by linarith [h.2]) d
      apply (m.trans e).trans_eq;apply sum_congr rfl;intro i hi';apply sum_congr rfl;intro j hj
      have vi:a i=τ*β k:=by dsimp [a,v,clearedAngle];rw [if_neg (members k hi').2,fix k i (members k hi').1]
      have vj:a j=τ*β k:=by dsimp [a,v,clearedAngle];rw [if_neg (members k hj).2,fix k j (members k hj).1]
      change _=vpair (rpart w) a i j-K*markTerm U r R i j
      rw [markTerm,if_neg (members k hi').2,mul_zero,sub_zero];unfold vpair;rw [level_true_gap lp S,vi,vj,←two_mul]
    have e:=(sum_le_sum (s:=univ) (fun k _=>cell k)).trans (drop_cross_bins q' F pos)
    simp only [F,sum_sub_distrib,←mul_sum] at e
    have cs:(∑i,r i*a i)=τ*C:=by unfold a C;rw [mul_sum];apply sum_congr rfl;intros;ring
    have mx:=level_saddle_max lp S va;change (Lk:ℝ)*(∑i,r i*a i)+(∑i,∑j,A i j)/2≤levelYang Lk r (apart w) at mx;rw [cs] at mx
    dsimp only [D];linarith
  have lim:Tendsto (fun τ:ℝ=>(Lk:ℝ)*τ*C+(∑k,Z k)/2+D) (𝓝[<]1) (𝓝 ((Lk:ℝ)*C+(∑k,Z k)/2+D)):=by
    simpa using (((((continuous_const.mul continuous_id).mul_const C).add_const ((∑k,Z k)/2)).add_const D).continuousAt (x:=1)).tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto lim;filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono (nhdsWithin_le_nhds (s:=Iio 1))] with τ t1 t0;exact run τ t0.le t1

#print axioms level_closed_marked_control
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

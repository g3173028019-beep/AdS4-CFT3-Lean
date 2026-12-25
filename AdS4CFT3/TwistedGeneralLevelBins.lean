import AdS4CFT3.TwistedGeneralLevelLimsup
import AdS4CFT3.TwistedVacuumBinning
/-! # Arbitrary-level genuine saddle lower comparison. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Filter Set Real
open scoped Topology
open AdS4CFT3
local notation "TCb" => TwistedContinuumCertificate.b
local notation "TCm" => TwistedContinuumCertificate.m
theorem level_true_gap {N k:ℕ}(kp:0<k){w:Point N}(S:State (levelTime k kp) w)(i j:Fin N):orderedGap (rpart w) i j=|rpart w i-rpart w j|:=by
  unfold orderedGap;split_ifs with lt
  · rw [abs_of_nonneg (sub_nonneg.mpr ((level_strict_radial_order kp S) lt).le)]
  · have e: rpart w i≤rpart w j:=(level_strict_radial_order kp S).antitone (le_of_not_gt lt)
    rw [abs_of_nonpos (sub_nonpos.mpr e)];ring
theorem level_open_test_lower {N M k:ℕ}(kp:0<k){w:Point N}(S:State (levelTime k kp) w)(q:Fin N→Option (Fin M))(u β:Fin M→ℝ)(B:Fin N→ℝ)
    {W T:ℝ}(W0:0≤W)(T0:0<T)(hb:∀i,|B i|≤Real.pi/4)(hk:∀k,|β k|≤Real.pi/4)
    (cell:∀k,∀i∈binFiber q (some k),rpart w i∈Icc (u k) (u k+W))
    (fixB:∀k,∀i∈binFiber q (some k),B i=β k){τ:ℝ}(lo:0≤τ)(hi:τ<1):
    (k:ℝ)*τ*(∑i,rpart w i*B i)+
    (∑k:Fin M,((binFiber q (some k)).card:ℝ)^2/(W+T)*(2*TCm (2*β k)-tailErr T))/2≤levelYang k (rpart w) (fun i=>τ*B i):=by
  let r:=rpart w
  let F:=fun k:Fin M=>((binFiber q (some k)).card:ℝ)^2/(W+T)*(2*TCm (2*β k)-tailErr T)
  let C:=∑i,r i*B i
  let a:=fun i=>τ*B i
  have aux (y:ℝ)(hy:|y|≤Real.pi/4): |τ*y|<Real.pi/4:=by rw [abs_mul,abs_of_nonneg lo];exact (mul_le_mul_of_nonneg_left hy lo).trans_lt (by nlinarith [mul_pos (sub_pos.mpr hi) Real.pi_pos])
  have ok:allowed a:=by intro i;exact abs_lt.mp (aux _ (hb i))
  have ha(k:Fin M):angle (2*(τ*β k)):=by have e:=abs_lt.mp (aux _ (hk k));constructor <;>linarith [e.1,e.2]
  have ee(k:Fin M):TCm (2*β k)≤pairMass (2*(τ*β k)):=by
    rw [pair_mass_exact (ha k)];unfold TwistedContinuumCertificate.m
    have sq:τ^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr hi.le) (show 0≤1+τ by linarith)]
    have bb:=mul_le_mul_of_nonneg_right sq (sq_nonneg (β k))
    apply mul_le_mul_of_nonneg_left _ (by positivity);nlinarith
  let g:=vpair r a
  have one(k:Fin M):F k≤∑i∈binFiber q (some k),∑j∈binFiber q (some k),g i j:=by
    let jset:=binFiber q (some k)
    have d:0≤(jset.card:ℝ)^2/(W+T):=by positivity
    have b:=cell_certificate jset r W0 T0 (ha k) (cell k)
    have h:F k≤(jset.card:ℝ)^2/(W+T)*(2*pairMass (2*(τ*β k))-tailErr T):=mul_le_mul_of_nonneg_left (by linarith [ee k]) d
    apply (h.trans b).trans_eq
    apply sum_congr rfl;intro i H;apply sum_congr rfl;intro j H'
    change potential |rpart w i-rpart w j| _=potential (orderedGap (rpart w) i j) (τ*B i+τ*B j)
    rw [level_true_gap kp S,fixB k i H,fixB k j H'];ring_nf
  have addP:=(sum_le_sum (s:=univ) (fun k _=>one k)).trans (drop_cross_bins q g (fun i j=>(potential_bounds _ (allowed_pair ok i j)).1))
  have e:∑i,r i*a i=τ*C:=by unfold C a;rw [mul_sum];exact sum_congr rfl (fun i _=>by ring)
  change _≤(k:ℝ)*(∑i,r i*a i)+(∑i,∑j,g i j)/2;rw [e];nlinarith
theorem level_closed_test_lower {N M k:ℕ}(kp:0<k){w:Point N}(S:State (levelTime k kp) w)(q:Fin N→Option (Fin M))(u β:Fin M→ℝ)(B:Fin N→ℝ)
    {W T:ℝ}(W0:0≤W)(T0:0<T)(hb:∀i,|B i|≤Real.pi/4)(hk:∀k,|β k|≤Real.pi/4)
    (cell:∀k,∀i∈binFiber q (some k),rpart w i∈Icc (u k) (u k+W))
    (fixB:∀k,∀i∈binFiber q (some k),B i=β k):
    (k:ℝ)*(∑i,rpart w i*B i)+
    (∑k:Fin M,((binFiber q (some k)).card:ℝ)^2/(W+T)*(2*TCm (2*β k)-tailErr T))/2≤levelYang k (rpart w) (apart w):=by
  let r:=rpart w
  let F:=fun k:Fin M=>((binFiber q (some k)).card:ℝ)^2/(W+T)*(2*TCm (2*β k)-tailErr T)
  let C:=∑i,r i*B i
  suffices run:∀τ:ℝ,0≤τ→τ<1→(k:ℝ)*τ*C+(∑k,F k)/2≤levelYang k r (apart w) by
    have lim:Tendsto (fun τ:ℝ=>(k:ℝ)*τ*C+(∑k,F k)/2) (𝓝[<] 1) (𝓝 ((k:ℝ)*C+(∑k,F k)/2)):=by
      simpa using ((((continuous_const.mul continuous_id).mul_const C).add_const ((∑k,F k)/2)).continuousAt (x:=1)).tendsto.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono (nhdsWithin_le_nhds (s:=Iio 1))] with τ et ep
    exact run τ ep.le et
  intro τ lo hi
  have ok:allowed (fun i=>τ*B i):=by
    intro i;apply abs_lt.mp;rw [abs_mul,abs_of_nonneg lo]
    apply (mul_le_mul_of_nonneg_left (hb i) lo).trans_lt;nlinarith [mul_pos (sub_pos.mpr hi) Real.pi_pos]
  exact (level_open_test_lower kp S q u β B W0 T0 hb hk cell fixB lo hi).trans (level_saddle_max kp S ok)

#print axioms level_closed_test_lower
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

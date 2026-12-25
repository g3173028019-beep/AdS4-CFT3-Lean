import AdS4CFT3.TwistedVacuumGramProbe
import AdS4CFT3.TwistedVacuumBinning
/-! # Weighted microscopic pair excess including cross-bin interactions
Subtract the quadratic compact probe from the physical potential at every
ordered pair. The residual kernel stays nonnegative across different bins;
within each bin its integrated curvature pays for the exact Gram excess. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real Set MeasureTheory
def taggedWeight {N M:ℕ}(q:Fin N→Option (Fin M))(g:Fin M→ℝ)(i:Fin N):ℝ:=match q i with |none=>0|some k=>g k
theorem tagged_mem {N M:ℕ}(q:Fin N→Option (Fin M))(g:Fin M→ℝ)(k:Fin M){i:Fin N}(hi:i∈binFiber q (some k)):
    taggedWeight q g i=g k:=by have e:q i=some k:=(mem_filter.mp hi).2;simp [taggedWeight,e]
theorem tagged_nonneg {N M:ℕ}(q:Fin N→Option (Fin M))(g:Fin M→ℝ)(gp:∀k,0≤g k)(i:Fin N):0≤taggedWeight q g i:=by unfold taggedWeight;split <;>simp [gp]
def probeRaw {N M:ℕ}(q:Fin N→Option (Fin M))(g:Fin M→ℝ)(x:Fin N→ℝ)(R:ℝ):ℝ:=
  ∑i,∑j,taggedWeight q g i*probe R |x i-x j|
def probeRef {N M:ℕ}(q:Fin N→Option (Fin M))(g:Fin M→ℝ)(W T R:ℝ):ℝ:=
  ∑k:Fin M,g k*(cellRef (binFiber q (some k)) W T*probeMoment R)
theorem raw_probe_ref {N M:ℕ}(x:Fin N→ℝ)(q:Fin N→Option (Fin M))(u g:Fin M→ℝ){W T R:ℝ}(wp:0≤W)(rp:0<R)(big:R≤T)
    (gp:∀k,0≤g k)(cell:∀k,∀i∈binFiber q (some k),x i∈Set.Icc (u k) (u k+W)):
    probeRef q g W T R≤probeRaw q g x R:=by
  let V:=fun i j=>taggedWeight q g i*probe R |x i-x j|
  have one(k:Fin M):g k*(cellRef (binFiber q (some k)) W T*probeMoment R)≤∑i∈binFiber q (some k),∑j∈binFiber q (some k),V i j:=by
    apply (mul_le_mul_of_nonneg_left (probe_ref _ _ wp rp big (cell k)) (gp k)).trans_eq
    unfold probeSum;rw [mul_sum];apply sum_congr rfl;intro i hi;rw [mul_sum];apply sum_congr rfl;intro j hj;dsimp [V];rw [tagged_mem q g k hi]
  exact (sum_le_sum (fun k _=>one k)).trans (drop_cross_bins q V (fun i j=>mul_nonneg (tagged_nonneg q g gp i) (probe_nonneg rp.le (abs_nonneg _))))
theorem probe_dominated {R s a c:ℝ}(rp:0≤R)(sp:0≤s)(ha:angle a)(floor:∀t∈Set.Icc 0 R,c≤pureK t a):
    c*probe R s≤potential s a:=by
  have cv:Continuous (fun t=>overlap t s):=by unfold overlap;fun_prop
  have h:=intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) rp ((cv.mul_const c).intervalIntegrable ..) ((cv.mul (pure_cont ha)).intervalIntegrable ..)
    (fun t ht=>mul_le_mul_of_nonneg_left (floor t ⟨ht.1.le,ht.2.le⟩) (le_max_right _ _))
  rw [intervalIntegral.integral_mul_const] at h;unfold probe;rw [mul_comm];exact h.trans (curvature_kernel_lower sp rp ha)
theorem raw_probe_excess {N M:ℕ}(x a:Fin N→ℝ)(q:Fin N→Option (Fin M))(u g β:Fin M→ℝ){W T R c:ℝ}(wp:0≤W)(rp:0<R)(big:R≤T)
    (pa:allowed a)(ba:∀k,angle (2*β k))
    (cell:∀k,∀i∈binFiber q (some k),x i∈Set.Icc (u k) (u k+W))(vals:∀k,∀i∈binFiber q (some k),a i=β k)
    (row:∀i j,∀t∈Set.Icc 0 R,c*taggedWeight q g i≤pureK t (a i+a j))(diag:∀k,∀t∈Set.Icc 0 R,c*g k≤pureK t (2*β k)):
    (∑k:Fin M,cellRef (binFiber q (some k)) W T*(2*pairMass (2*β k)-tailErr T))+
       c*(probeRaw q g x R-probeRef q g W T R)≤∑i,∑j,potential |x i-x j| (a i+a j):=by
  let H:=fun i j=>potential |x i-x j| (a i+a j)
  let P:=fun i j=>taggedWeight q g i*probe R |x i-x j|
  let F:=fun i j=>H i j-c*P i j
  let Z:=fun k:Fin M=>cellRef (binFiber q (some k)) W T*(2*pairMass (2*β k)-tailErr T)
  let B:=fun k:Fin M=>g k*(cellRef (binFiber q (some k)) W T*probeMoment R)
  have nn(i j):0≤F i j:=by
    have h:=probe_dominated rp.le (abs_nonneg (x i-x j)) (allowed_pair pa i j) (row i j)
    change 0≤potential |x i-x j| (a i+a j)-c*(taggedWeight q g i*probe R |x i-x j|);linarith
  have one(k:Fin M):Z k-c*B k≤∑i∈binFiber q (some k),∑j∈binFiber q (some k),F i j:=by
    let J:=binFiber q (some k)
    have h:=gram_surplus J x wp rp big (ba k) (diag k) (cell k)
    have eq:(∑i∈J,∑j∈J,F i j)=(∑i∈J,∑j∈J,potential |x i-x j| (2*β k))-(c*g k)*probeSum J x R:=by
      unfold probeSum;rw [Finset.mul_sum,←sum_sub_distrib];apply sum_congr rfl;intro i hi
      rw [mul_sum,←sum_sub_distrib];apply sum_congr rfl;intro j hj
      dsimp [F,H,P];rw [vals k i hi,vals k j hj,tagged_mem q g k hi,←two_mul];ring
    change _≤∑i∈J,∑j∈J,F i j;rw [eq]
    change Z k+(c*g k)*(probeSum J x R-cellRef J W T*probeMoment R)≤_ at h;dsimp [B];linarith
  have tot:=(sum_le_sum (s:=univ) (fun k _=>one k)).trans (drop_cross_bins q F nn)
  simp only [F,sum_sub_distrib,←mul_sum] at tot
  change (∑k,Z k)+c*((∑i,∑j,P i j)-(∑k,B k))≤(∑i,∑j,H i j)
  linarith
#print axioms raw_probe_excess
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy


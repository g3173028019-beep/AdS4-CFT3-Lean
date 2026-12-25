import AdS4CFT3.TwistedFlavorSelectedPairKernel
import AdS4CFT3.TwistedFlavorGenuineWeylUI
/-! # Uniform cutoff budget in the original selected genus-three handle
The inner and outer cutoffs can be independently tightened *after* the
finite-rank tail theorem is applied. This is the uniformity needed for
matching an exhausting sequence of continuum annuli.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent Baryonic FlavorCertificate RadialBethe
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

theorem true_selected_cutoff_bound {p:Region} {η u v δ T B:ℝ} (up:0<u) (uδ:u≤δ)
    (Tv:T≤v) (bp:0≤B) (bd:∀q,|wallSelector p q|≤B)
    {n k:ℕ} (hk:0<k) {w:Point n} (S:State p (levelTime k hk) η w) :
    |selectedDiskSum p w-markedBand η u v w (mixedDisk p η)|≤
    (1+B)*(nearMass w δ (fun i j=>genuineDiskPair p w i j+|signedPairAt p w i j|)+removedDiskMass p w T) := by
  let d:=fun i j:Fin n=>|rpart w j-rpart w i|
  let F:=selectedPair p w;let L:=fun i j:Fin n=>genuineDiskPair p w i j+|signedPairAt p w i j|
  let G:=fun i j:Fin n=>if u<d i j ∧ d i j≤v then F i j else 0
  let I:=fun i j:Fin n=>if d i j≤δ then L i j else 0
  let O:=fun i j:Fin n=>if T≤d i j then L i j else 0
  have m:markedBand η u v w (mixedDisk p η)=(∑i,∑j∈univ.erase i,G i j)/sizeScale n:=by
    unfold markedBand;simp_rw [mixed_disk_actual]
    congr 1;apply sum_congr rfl;intro i _
    have g(j:Fin n):diskDist w i j=d i j:=abs_sub_comm .. 
    simp_rw [g]
    change (∑j,G i j)=_
    have z:G i i=0:=by simp [G,d,not_lt.mpr up.le]
    simpa only [z,add_zero] using (sum_erase_add (f:=G i) univ (mem_univ i)).symm
  have cost(i j:Fin n)(ij:i≠j):0≤L i j:=
    add_nonneg (genuine_disk_pair_nonneg hk S ij) (abs_nonneg _)
  have one(i j:Fin n)(ij:i≠j):|F i j|≤(1+B)*L i j:=by
    have nn:=genuine_disk_pair_nonneg hk S ij
    have r:=abs_add_le (genuineDiskPair p w i j) (wallSelector p (2*apart w i)*signedPairAt p w i j)
    rw [abs_of_nonneg nn,abs_mul] at r
    have c:=mul_le_mul_of_nonneg_right (bd (2*apart w i)) (abs_nonneg (signedPairAt p w i j))
    dsimp [F,L,selectedPair];nlinarith only [r,c,mul_nonneg bp nn,abs_nonneg (signedPairAt p w i j)]
  have chk(i j:Fin n)(ij:i≠j):|F i j-G i j|≤(1+B)*(I i j+O i j):=by
    have nn:=cost i j ij;have cap:=one i j ij;have c:0≤1+B:=by linarith
    have ni:0≤I i j:=by dsimp [I];split_ifs <;> first | assumption | exact le_rfl
    have no:0≤O i j:=by dsimp [O];split_ifs <;>first | assumption | exact le_rfl
    by_cases win:u<d i j ∧ d i j≤v
    · simp only [G,if_pos win,sub_self,abs_zero];exact mul_nonneg c (add_nonneg ni no)
    · simp only [G,if_neg win,sub_zero]
      apply cap.trans;apply mul_le_mul_of_nonneg_left _ c
      by_cases near:d i j≤δ
      · rw [show I i j=L i j from if_pos near];linarith only [no]
      · have far:T≤d i j:=by by_contra! hh;exact win ⟨lt_of_le_of_lt uδ (lt_of_not_ge near),hh.le.trans Tv⟩
        rw [show O i j=L i j from if_pos far];linarith only [ni]
  have id:nearMass w δ L+removedDiskMass p w T=(∑i,∑j∈univ.erase i,(I i j+O i j))/sizeScale n:=by
    simp only [sum_add_distrib,add_div];rfl
  change |selectedDiskSum p w-markedBand η u v w (mixedDisk p η)|≤(1+B)*(nearMass w δ L+_)
  rw [m,id,←mul_div_assoc,selectedDiskSum,←sub_div,abs_div,
    abs_of_nonneg (show 0≤sizeScale n by unfold sizeScale;positivity),←sum_sub_distrib]
  simp_rw [←sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (show 0≤sizeScale n by unfold sizeScale;positivity)
  rw [mul_sum];simp_rw [mul_sum];apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum;intro i _
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum (fun j hj=>chk i j (ne_of_mem_erase hj).symm)

def innerCut (m:ℕ):ℝ:=1/((m:ℝ)+1)
def outerCut (m:ℕ):ℝ:=(m:ℝ)+1
theorem innerCut_pos (m:ℕ): 0 < innerCut m:=by unfold innerCut;positivity
theorem innerCut_le_outer (m:ℕ):innerCut m≤outerCut m:=by
  unfold innerCut outerCut;rw [div_le_iff₀ (by positivity)];nlinarith only [Nat.cast_nonneg (α:=ℝ) m,sq_nonneg (m:ℝ)]
theorem innerCut_antitone : Antitone innerCut:=by
  intro i j ij;unfold innerCut;apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  linarith only [show (i:ℝ)≤j by exact_mod_cast ij]
theorem outerCut_monotone : Monotone outerCut:=by
  intro i j ij;dsimp [outerCut];exact add_le_add_left (by exact_mod_cast ij) _
theorem cofinal_cut {δ T:ℝ} (dp:0<δ) :
    ∀ᶠ m:ℕ in atTop,innerCut m<δ ∧ T≤outerCut m := by
  obtain ⟨j,jp⟩:=exists_nat_gt (max (1/δ) T)
  filter_upwards [eventually_ge_atTop j] with n jn
  have v:(j:ℝ)≤n:=by exact_mod_cast jn
  have a:=le_max_left (1/δ) T;have b:=le_max_right (1/δ) T
  have big:1/δ<(n:ℝ)+1:=by linarith
  constructor
  · unfold innerCut;apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [(div_lt_iff₀ dp).mp big]
  · dsimp [outerCut];linarith

theorem selected_uniform_annulus_tail {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η)
    (w:∀n,Point n) (S:∀n,State p (levelTime k hk) η (w n)) {ε:ℝ} (ep:0<ε) :
    ∀ᶠ m:ℕ in atTop,∀ᶠ n:ℕ in atTop,
      |selectedDiskSum p (w n)-markedBand η (innerCut m) (outerCut m) (w n) (mixedDisk p η)|<ε := by
  obtain ⟨B,bp,b⟩:=selector_global_cap p
  let e:=ε/(2*(1+B))
  have p0:0<2*(1+B):=by positivity
  have e0:0<e:=div_pos ep p0
  have ee:e*(2*(1+B))=ε:=div_mul_cancel₀ ε p0.ne'
  obtain ⟨δ,dp,_,near⟩:=true_chiral_uv_integrable hk ha hb h e0
  obtain ⟨T,_,far⟩:=genuine_far_rows_negligible hk h w S e0
  filter_upwards [cofinal_cut (T:=T) dp] with m hcut
  filter_upwards [near,far] with n small low
  have R:=true_selected_cutoff_bound (innerCut_pos m) hcut.1.le hcut.2 bp.le b hk (S n)
  have c:=add_lt_add (small (w n) (S n)) low
  have U:=mul_lt_mul_of_pos_left c (show 0<1+B by positivity)
  exact R.trans_lt (U.trans_eq (by linarith only [ee]))

#print axioms selected_uniform_annulus_tail
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

import AdS4CFT3.TwistedFlavorHandleFarReplacement
/-!
# Uniform bounded-band replacement for the original handle

Large-pair removal commutes with the absolute value of each diagonal
Bethe force only as a controlled inequality. Derive the genuine
bounded-band criterion in the correct order: choose the radial
cutoff first, then take all sufficiently large ranks.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Filter FlavorCertificate Independent Baryonic Chamber Chamber.Homotopy
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def signedPairAt {n:ℕ} (p:Region) (w:Point n) (i j:Fin n) : ℝ :=
  signedDisk p (apart w i+apart w j) |rpart w j-rpart w i|
def outsidePart {n:ℕ} (w:Point n) (T:ℝ) (f:Fin n→Fin n→ℝ) (i:Fin n) : ℝ :=
  ∑j∈univ.erase i,if T≤|rpart w j-rpart w i| then f i j else 0
def bandRow {n:ℕ} (p:Region) (k:ℕ) (w:Point n) (T:ℝ) (i:Fin n) : ℝ :=
  (diskPressureRow p w i-outsidePart w T (genuineDiskPair p w) i)/Real.sqrt n+
    |(k:ℝ)*position w i+(diskForceRow p w i-outsidePart w T (signedPairAt p w) i)/Real.sqrt n|
def bandDefect {n:ℕ} (p:Region) (η:ℝ) (k:ℕ) (w:Point n) (T:ℝ) : ℝ :=
  (∑i,(bandRow p k w T i-profilePressure p η k (position w i)))/(n:ℝ)

theorem outer_parts_cost {n k:ℕ} (hk:0<k) {p:Region} {η:ℝ} {w:Point n}
    (S:State p (levelTime k hk) η w) (T:ℝ) (i:Fin n) :
    |outsidePart w T (genuineDiskPair p w) i|+|outsidePart w T (signedPairAt p w) i|≤
      ∑j∈univ.erase i,removeAt p w T i j := by
  unfold outsidePart
  apply (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)).trans
  rw [←sum_add_distrib];apply sum_le_sum;intro j hj
  unfold removeAt signedPairAt;dsimp only
  split_ifs with far
  · rw [abs_of_nonneg (genuine_disk_pair_nonneg hk S (ne_of_mem_erase hj).symm)]
  · simp

theorem band_row_error {n k:ℕ} (hk:0<k) {p:Region} {η:ℝ} {w:Point n}
    (S:State p (levelTime k hk) η w) (T:ℝ) (i:Fin n) :
    |observedDiskRow p k w i-bandRow p k w T i|≤(∑j∈univ.erase i,removeAt p w T i j)/Real.sqrt n := by
  let P:=diskPressureRow p w i;let F:=diskForceRow p w i;let x:=(k:ℝ)*position w i;let d:=Real.sqrt n
  let U:=outsidePart w T (genuineDiskPair p w) i;let V:=outsidePart w T (signedPairAt p w) i
  let a:=x+F/d;let b:=x+(F-V)/d
  have z:a-b=V/d:=by dsimp [a,b];ring
  have A:abs (|a|-|b|)≤|V|/d:=by
    apply (abs_abs_sub_abs_le_abs_sub a b).trans
    rw [z,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  have E:P/d+|a|-((P-U)/d+|b|)=U/d+(|a|-|b|):=by ring
  change |P/d+|a|-((P-U)/d+|b|)|≤_
  rw [E]
  apply (abs_add_le ..).trans
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (add_le_add_right A (|U|/d)).trans
  rw [←add_div];exact div_le_div_of_nonneg_right (outer_parts_cost hk S T i) (Real.sqrt_nonneg _)

theorem band_defect_error {n k:ℕ} (hk:0<k) {p:Region} {η:ℝ} {w:Point n}
    (S:State p (levelTime k hk) η w) (T:ℝ) :
    |signedRowDefect p η k w-bandDefect p η k w T|≤removedDiskMass p w T := by
  unfold signedRowDefect bandDefect
  rw [←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n (α:=ℝ)),←sum_sub_distrib]
  simp only [sub_sub_sub_cancel_right]
  have B:=(abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) (fun i _=>band_row_error hk S T i))
  apply (div_le_div_of_nonneg_right B (Nat.cast_nonneg n (α:=ℝ))).trans_eq
  rw [←sum_div];unfold removedDiskMass sizeScale;ring

theorem original_bounded_band_replacement {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) (w:∀n,Point n)
    (S:∀n,State p (levelTime k hk) η (w n)) {ε:ℝ} (ep:0<ε) :
    ∃T:ℝ,1≤T ∧ ∀ᶠ n:ℕ in atTop,
      |Real.log ‖physicalHandle k p η (w n)‖/sizeScale n-bandDefect p η k (w n) T-
         predictedHandleCoefficient (sortedD p η) k|<ε := by
  let C:=predictedHandleCoefficient (sortedD p η) k
  have em:0<ε/2:=half_pos ep
  obtain ⟨T,tp,far⟩:=genuine_far_rows_negligible hk h w S em
  have L:=original_coefficient_minus_row_defect hk ha hb h w S
  refine ⟨T,tp,?_⟩
  filter_upwards [far,Metric.tendsto_nhds.mp L (ε/2) em] with n f lm
  rw [Real.dist_eq] at lm
  let A:=Real.log ‖physicalHandle k p η (w n)‖/sizeScale n
  let d:=signedRowDefect p η k (w n);let b:=bandDefect p η k (w n) T
  have B:|d-b|<ε/2:=(band_defect_error hk (S n) T).trans_lt f
  change |A-d-C|<ε/2 at lm
  change |A-b-C|<ε
  rw [show A-b-C=(A-d-C)+(d-b) by ring]
  exact (abs_add_le ..).trans_lt (by linarith only [lm,B])

#print axioms original_bounded_band_replacement
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

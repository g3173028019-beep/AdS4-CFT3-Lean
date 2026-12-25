import AdS4CFT3.TwistedFlavorMarkedScanRate
/-!
# Sharpness of the marked two-scan collision criterion

The thick angular bands deliberately overcount dangerous pairs. Enlarging
them costs only a fixed shift in the logarithmic scale, not a rank-dependent
loss. Conversely, the total number of marked bonds up to *any* cutoff is
bounded by twice the sum of row heights plus O(N). At a valid stopping
depth the intrinsic o(N sqrt N) criterion and the marked-bond criterion
are equivalent; no information about the self-pole magnitude is lost.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Filter Chamber Chamber.Homotopy Independent Baryonic
open AdS4CFT3.Twisted.RadialPinning AdS4CFT3.Twisted.MarkedNeighbors
open scoped Topology

theorem expCut_add (j m : ℕ) : expCut (j+m)=expCut j*expCut m := by
  simp [expCut,neg_add,Real.exp_add,mul_comm]

theorem band_shift_exists {γ : ℝ} (pos : 0<γ) : ∃ L : ℕ,2≤γ*Real.exp (L:ℝ) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (2/γ)
  refine ⟨L,?_⟩
  have e : 2/γ≤Real.exp (L:ℝ) := by linarith [Real.add_one_le_exp (L:ℝ)]
  exact (div_le_iff₀ pos).mp e |>.trans_eq (mul_comm ..)

theorem shifted_windows {γ : ℝ} (pos : 0<γ) {L : ℕ} (wide : 2≤γ*Real.exp (L:ℝ)) (m : ℕ) :
    expCut (L+m)≤expCut m ∧ expCut (L+m)/γ≤expCut m/2 := by
  rw [expCut_add]
  have p := expCut_pos m
  have Lp := Real.exp_pos (L:ℝ)
  have h : expCut L=1/Real.exp (L:ℝ) := by simp [expCut,Real.exp_neg,one_div]
  constructor
  · exact mul_le_of_le_one_left p.le (expCut_le_one L)
  · rw [h,div_le_div_iff₀ pos (by norm_num : (0:ℝ)<2)]
    field_simp
    nlinarith only [wide,mul_le_mul_of_nonneg_right wide p.le]

theorem near_upgrade {N : ℕ} (p : Region) (w : Point N) (side : Bool) {r s ε δ : ℝ}
    (rs : r≤s) (ed : ε≤δ) :
    nearSites (wallSites p w side r) (rpart w) ε ⊆ nearSites (wallSites p w side s) (rpart w) δ := by
  intro i hi
  obtain ⟨hm,j,jm,ij,dist⟩ := mem_near.mp hi
  have mark : wallSites p w side r⊆wallSites p w side s :=
    fun _ h=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.trans_le rs⟩
  exact mem_near.mpr ⟨mark hm,j,mark jm,ij,dist.trans_le ed⟩

theorem shifted_scan_upper {N k : ℕ} {p : Region} {w : Point N} {η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hk : 0<k) (S : State p (levelTime k hk) η w)
    {L : ℕ} (wide : 2≤cosFloor p*Real.exp (L:ℝ)) (m : ℕ) :
    wallScan p w (L+m)≤2*(dangerRows p w (expCut m)).card := by
  have shift := shifted_windows (floor_positive p ha hb) wide m
  have order := (strict_order hk S).antitone
  have side (b : Bool) : shortCount p w b (expCut (L+m)/cosFloor p) (expCut (L+m))≤
      (dangerRows p w (expCut m)).card :=
    (near_card_lower order _).trans (card_le_card ((near_upgrade p w b shift.2 shift.1).trans
      (marked_thin_implies_unsafe ha hb S (expCut_le_one m) b)))
  simpa [wallScan,two_mul] using add_le_add (side true) (side false)

theorem elementary_scan_upper {N k : ℕ} {p : Region} {w : Point N} {η : ℝ}
    (hk : 0<k) (S : State p (levelTime k hk) η w) (m : ℕ) : wallScan p w m≤2*N := by
  have order := (strict_order hk S).antitone
  have each (side : Bool) : shortCount p w side (expCut m/cosFloor p) (expCut m)≤N :=
    (near_card_lower order _).trans (by
      simpa using card_le_univ (nearSites (wallSites p w side (expCut m/cosFloor p)) (rpart w) (expCut m)))
  simpa [wallScan,two_mul] using add_le_add (each true) (each false)

theorem truncated_rows_height {N : ℕ} {p : Region} {w : Point N} {t η : ℝ}
    (S : State p t η w) (M : ℕ) :
    (∑ m∈range M,(dangerRows p w (expCut m)).card)≤∑ i,logHeight (rowClear p w i) := by
  let x := rowClear p w
  let U := max M (maxHeight x)
  have bound (i) : logHeight (x i)≤U :=
    (le_sup (f:=logHeight ∘ x) (mem_univ i)).trans (le_max_right ..)
  have layers := finite_height_layers (fun i=>logHeight (x i)) U bound
  have pos (i : Fin N) : 0<x i := rowClear_pos S i
  simp only [active_height (pos _) _] at layers
  calc
    _ ≤ ∑ m∈range U,(dangerRows p w (expCut m)).card :=
      sum_le_sum_of_subset (range_subset_range.mpr (le_max_left ..))
    _ = _ := layers

theorem scan_total_upper {N k : ℕ} {p : Region} {w : Point N} {η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hk : 0<k) (S : State p (levelTime k hk) η w)
    {L : ℕ} (wide : 2≤cosFloor p*Real.exp (L:ℝ)) (M : ℕ) :
    scanTotal p w M≤2*(L*N+∑ i,logHeight (rowClear p w i)) := by
  have grow : scanTotal p w M≤scanTotal p w (L+M) :=
    sum_le_sum_of_subset (range_subset_range.mpr (by omega))
  have init := sum_le_sum (s:=range L) (fun m _=>elementary_scan_upper hk S m)
  have deep := sum_le_sum (s:=range M) (fun m _=>shifted_scan_upper ha hb hk S wide m)
  simp [nsmul_eq_mul] at init
  rw [←mul_sum] at deep
  have exactCost := deep.trans (Nat.mul_le_mul_left 2 (truncated_rows_height S M))
  have plus := add_le_add init exactCost
  unfold scanTotal at grow
  rw [sum_range_add] at grow
  exact grow.trans (by convert plus using 1 <;> ring)

theorem scan_total_from_price {N k : ℕ} {p : Region} {w : Point N} {η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hk : 0<k) (S : State p (levelTime k hk) η w)
    {L : ℕ} (wide : 2≤cosFloor p*Real.exp (L:ℝ)) (M : ℕ) :
    (scanTotal p w M:ℝ)≤2*((L:ℝ)*(N:ℝ)+(∑ i,Real.log (1+(rowClear p w i)⁻¹))+(N:ℝ)) := by
  have q := scan_total_upper ha hb hk S wide M
  have r : (scanTotal p w M:ℝ)≤2*((L:ℝ)*(N:ℝ)+∑ i,(logHeight (rowClear p w i):ℝ)) := by
    exact_mod_cast q
  have h := sum_le_sum (s:=univ) (fun i _=>(price_and_height (rowClear_pos S i) (rowClear_le_one p w i)).2)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  linarith only [r,h]

#print axioms scan_total_upper
#print axioms scan_total_from_price
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

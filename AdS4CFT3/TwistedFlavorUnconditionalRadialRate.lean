import AdS4CFT3.TwistedFlavorGeometricExclusion
import AdS4CFT3.TwistedFlavorCanonicalWallClearance
/-!
# Unconditional radial and pole-removed Bethe Jacobian rates

Strict chemical splitting, a fixed positive level and an interior
baryonic phase suffice. There is no spacing assumption, no continuum
convergence, no tail count, and no given regularity of the angular
marks. The microscopic spacing *where it matters* follows from the two
ends of the discrete phase equation and the uniform single-pole margin.
Only diagonal same-colour chiral poles have been divided out.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Filter Matrix Chamber Chamber.Homotopy Independent Baryonic
open AdS4CFT3.Twisted.RadialPinning AdS4CFT3.Twisted.MarkedNeighbors
open scoped Topology Matrix

def chemicalRatio (p : Region) : ℝ := min 1 (cosFloor p)

theorem intrinsic_exclusion {N k : ℕ} {p : Region} {w : Point N} {η : ℝ}
    (D : ClusterSettings p k) (ha : 0<p.α) (hb : 0<p.β) (hk : 0<k) (hn : 0<N)
    (S : State p (levelTime k hk) η w) (i : Fin N) :
    excludedScale N (chemicalRatio p*D.width) D.amp≤rowClear p w i := by
  let R := excludedScale N D.width D.amp
  let σ := chemicalRatio p
  let ε := σ*R
  have sp : 0<σ := lt_min zero_lt_one (floor_positive p ha hb)
  have s1 : σ≤1 := min_le_left .. 
  have sγ : σ≤cosFloor p := min_le_right ..
  have A1 := (by norm_num : (1:ℝ)≤2).trans D.amp_two
  have N1 : 1≤(N:ℝ) := by exact_mod_cast hn
  have pw := one_le_pow₀ (n:=rounds N) (one_le_mul_of_one_le_of_one_le A1 N1)
  have rp : 0<R := div_pos D.width_pos (zero_lt_one.trans_le pw)
  have R1 : R≤1 := (div_le_one (zero_lt_one.trans_le pw)).mpr (D.width_one.trans pw)
  have er : ε≤R := mul_le_of_le_one_left rp.le s1
  have width : ε/cosFloor p≤R := (div_le_iff₀ (floor_positive p ha hb)).mpr
    (by simpa [ε,mul_comm] using mul_le_mul_of_nonneg_right sγ rp.le)
  have ident : excludedScale N (chemicalRatio p*D.width) D.amp=ε := by
    dsimp [ε,R,σ,excludedScale];ring
  rw [ident]
  by_contra! bad
  have hi : i∈dangerRows p w ε := mem_filter.mpr ⟨mem_univ _,bad⟩
  have crowded := unsafe_rows_in_marked_cloud ha hb S (er.trans R1) hi
  have impossible (side : Bool) (hit : i∈nearSites (wallSites p w side (ε/cosFloor p)) (rpart w) ε) : False := by
    obtain ⟨mi,j,mj,ij,dist⟩ := mem_near.mp hit
    have I : i∈wallBox p w side (rpart w i) R := by
      apply box_member.mpr
      exact ⟨by simpa using rp.le,(mem_filter.mp mi).2.le.trans width⟩
    have J : j∈wallBox p w side (rpart w i) R := box_member.mpr
      ⟨dist.le.trans er,(mem_filter.mp mj).2.le.trans width⟩
    exact ij (card_le_one_iff.mp (forbidden_two_site_box D ha hb hk hn S side _) I J)
  exact (mem_union.mp crowded).elim (impossible true) (impossible false)

theorem genuine_joint_clearance_bound {k : ℕ} {p : Region} (ha : 0<p.α) (hb : 0<p.β) (hk : 0<k) :
    ∃ L A : ℝ,0<L ∧ L≤1 ∧ 1≤A ∧ ∀ {N : ℕ} {η : ℝ} {w : Point N},0<N →
      State p (levelTime k hk) η w → ∀ i,excludedScale N L A≤rowClear p w i := by
  obtain ⟨D⟩ := cluster_settings ha hb hk
  have g : 0<chemicalRatio p := lt_min zero_lt_one (floor_positive p ha hb)
  have s1 : chemicalRatio p≤1 := min_le_left .. 
  exact ⟨_,_,mul_pos g D.width_pos,(mul_le_of_le_one_left D.width_pos.le s1).trans D.width_one,
    (by norm_num : (1:ℝ)≤2).trans D.amp_two,fun hn S=>intrinsic_exclusion D ha hb hk hn S⟩

/-- Both physical limits at their original names. A uniform *joint*
clearance is derived, not supplied by the caller; a small radial gap
away from a common chemical wall need not satisfy any estimate. -/
theorem genuine_unconditional_determinant_rates {k : ℕ} (hk : 0<k) {p : Region} {η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hη : Independent.allowed p η)
    (w : (N:ℕ)→Point N) (S : ∀ n,State p (levelTime k hk) η (w n)) :
    (Tendsto (fun n => Real.log (radialSchur (k:ℝ) (fun i j=>coeff p (dif (w n) i j))).det/
      sizeScale n) atTop (𝓝 0)) ∧
    Tendsto (fun n => Real.log (poleRemovedJacobian (k:ℝ) (fun i j=>coeff p (dif (w n) i j)))/
      sizeScale n) atTop (𝓝 0) := by
  obtain ⟨L,A,Lp,L1,A1,lower⟩ := genuine_joint_clearance_bound ha hb hk
  let δ := fun n=>excludedScale n L A
  have pos (n : ℕ) (hn : 0<n) : 0<δ n :=
    div_pos Lp (pow_pos (mul_pos (zero_lt_one.trans_le A1) (by exact_mod_cast hn)) _)
  apply genuine_canonical_rates hk ha hb hη w S
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (exclusion_log_cost Lp L1 A1)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_nonneg (sum_nonneg (fun i _=>Real.log_nonneg (by linarith [inv_nonneg.mpr (rowClear_pos (S n) i).le])))
      (scale_pos hn).le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have np : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    have upper := sum_le_sum (s:=univ) (fun (i : Fin n) _=>
      Real.log_le_log (show 0<1+(rowClear p (w n) i)⁻¹ by have := rowClear_pos (S n) i;positivity)
        (add_le_add le_rfl ((inv_le_inv₀ (rowClear_pos (S n) i) (pos n hn)).mpr (lower hn (S n) i))))
    have row : (∑ i,Real.log (1+(rowClear p (w n) i)⁻¹))≤(n:ℝ)*Real.log (1+(δ n)⁻¹) := by
      simpa [nsmul_eq_mul] using upper
    calc
      _ ≤ (n:ℝ)*Real.log (1+(δ n)⁻¹)/sizeScale n := div_le_div_of_nonneg_right row (scale_pos hn).le
      _ = _ := by dsimp [sizeScale,δ];field_simp

#print axioms genuine_joint_clearance_bound
#print axioms genuine_unconditional_determinant_rates
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

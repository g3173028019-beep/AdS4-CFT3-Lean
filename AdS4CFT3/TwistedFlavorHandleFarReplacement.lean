import AdS4CFT3.TwistedFlavorHandleRoundComparison
import AdS4CFT3.TwistedFlavorPhysicalHandleUpper
/-!
# No large-separation hypothesis in the open microscopic replacement

The genuine four-flavor exponential pair cloud at exponent 1/2,
combined with the disk decay at exponent 1, removes arbitrarily
large separations from *both* off-diagonal row observables uniformly
in large rank. This is an L¹ row error: opposite chiral signs never
make the cutoff look artificially good.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set Finset Filter FlavorCertificate Independent Baryonic Chamber Chamber.Homotopy
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def removeAt {n:ℕ} (p:Region) (w:Point n) (T:ℝ) (i j:Fin n) : ℝ :=
  let s:=|rpart w j-rpart w i|
  if T≤s then genuineDiskPair p w i j+abs (signedDisk p (apart w i+apart w j) s) else 0
def removedDiskMass {n:ℕ} (p:Region) (w:Point n) (T:ℝ) : ℝ :=
  (∑i,∑j∈univ.erase i,removeAt p w T i j)/sizeScale n

theorem original_force_dominated {n k:ℕ} (hk:0<k) {p:Region} {η:ℝ} {w:Point n}
    (S:State p (levelTime k hk) η w) {i j:Fin n} (ij:i≠j) :
    |signedDisk p (apart w i+apart w j) (|rpart w j-rpart w i|)|≤genuineDiskPair p w i j := by
  rw [abs_sub_comm (rpart w j) (rpart w i),←original_off_force_disk hk S i j]
  exact force_by_pair_pressure hk S ij

theorem removed_pair_bound {n k:ℕ} (hk:0<k) {p:Region} {η T:ℝ} {w:Point n}
    (S:State p (levelTime k hk) η w) (tp:1≤T) {i j:Fin n} (ij:i≠j) :
    0≤removeAt p w T i j ∧ removeAt p w T i j≤
      (2*farConstant*Real.exp (-T/2))*Real.exp (-(1/2)*|rpart w j-rpart w i|) := by
  let s:=|rpart w j-rpart w i|;let c:=2*farConstant
  have cp:0≤c:=mul_nonneg (by norm_num) farConstant_pos.le
  unfold removeAt;dsimp only
  by_cases far:T≤s
  · rw [if_pos far]
    have f:=original_force_dominated hk S ij
    have K:genuineDiskPair p w i j≤farConstant*Real.exp (-s):=far_pair_upper _ _ _ (tp.trans far)
    have decay:Real.exp (-s)≤Real.exp (-T/2)*Real.exp (-(1/2)*s):=by rw [←Real.exp_add];exact Real.exp_le_exp.mpr (by linarith)
    have cap:=mul_le_mul_of_nonneg_left decay cp
    refine ⟨add_nonneg (genuine_disk_pair_nonneg hk S ij) (abs_nonneg _),?_⟩
    change _≤(2*farConstant*Real.exp (-T/2))*Real.exp (-(1/2)*s)
    dsimp only [c] at cap
    linarith only [cap,f,K]
  · rw [if_neg far];exact ⟨le_rfl,by positivity [farConstant_pos]⟩

theorem finite_removed_mass {n k:ℕ} (hk:0<k) {p:Region} {η T:ℝ} {w:Point n}
    (S:State p (levelTime k hk) η w) (tp:1≤T) :
    removedDiskMass p w T≤(2*farConstant*Real.exp (-T/2))*
      ((∑i,∑j,Real.exp (-(1/2)*|rpart w i-rpart w j|))/sizeScale n) := by
  let u:=2*farConstant*Real.exp (-T/2);let s:=fun i j=>Real.exp (-(1/2)*|rpart w i-rpart w j|)
  have up:0≤u:=mul_nonneg (mul_nonneg (by norm_num) farConstant_pos.le) (Real.exp_pos _).le
  have row(i:Fin n):(∑j∈univ.erase i,removeAt p w T i j)≤∑j,u*s i j:=by
    apply (sum_le_sum (s:=univ.erase i) (fun j hj=>?_:∀j∈univ.erase i,removeAt p w T i j≤u*s i j)).trans
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _=>mul_nonneg up (Real.exp_pos _).le)
    · rw [show s i j=Real.exp (-(1/2)*|rpart w j-rpart w i|) by dsimp [s];rw [abs_sub_comm]]
      exact (removed_pair_bound hk S tp (ne_of_mem_erase hj).symm).2
  have all:=sum_le_sum (s:=univ) (fun i _=>row i)
  simp only [←mul_sum] at all
  apply (div_le_div_of_nonneg_right all (show 0≤sizeScale n by dsimp [sizeScale];positivity)).trans_eq
  dsimp only [u,s];ring

/-- Fix the angular splittings and the true saddles. One cutoff works
simultaneously for all sufficiently large ranks. -/
theorem genuine_far_rows_negligible {k:ℕ} (hk:0<k) {p:Region} {η:ℝ} (h:Independent.allowed p η)
    (w:∀n,Point n) (S:∀n,State p (levelTime k hk) η (w n)) {ε:ℝ} (ep:0<ε) :
    ∃T:ℝ,1≤T ∧ ∀ᶠ n:ℕ in atTop,removedDiskMass p (w n) T<ε := by
  obtain ⟨B,cap⟩:=bounded_cloud hk h (a:=1/2) (by norm_num) w S
  let C:=2*farConstant*(|B|+1)
  have lim:Tendsto (fun t:ℝ=>C*Real.exp (-t/2)) atTop (𝓝 0):=by
    have toinf:Tendsto (fun t:ℝ=>t/2) atTop atTop:=tendsto_id.atTop_div_const (by norm_num)
    simpa [neg_div] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp toinf).const_mul C
  obtain ⟨T,tp,small⟩:=((eventually_ge_atTop (1:ℝ)).and (lim.eventually_lt_const ep)).exists
  refine ⟨T,tp,?_⟩;filter_upwards [cap] with n nc
  have u:0≤2*farConstant*Real.exp (-T/2):=by positivity [farConstant_pos]
  have A:=finite_removed_mass hk (S n) tp
  change (∑i,∑j,Real.exp (-(1/2)*|rpart (w n) i-rpart (w n) j|))/sizeScale n≤B at nc
  have ub:=mul_le_mul_of_nonneg_left (nc.trans ((le_abs_self B).trans (by linarith : |B|≤|B|+1))) u
  dsimp [C] at small
  exact A.trans_lt (ub.trans_lt (by linarith only [small]))

#print axioms genuine_far_rows_negligible
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

import AdS4CFT3.TwistedFlavorCrowdingCensus
import AdS4CFT3.TwistedRadialLogLayerCensus
/-!
# Large-rank Jacobian criterion from marked nearest-neighbor scans

At precision exp(-m) scan two radially ordered lists, one per chemical
wall. Sum the number of short consecutive bonds across all tested scales,
stopping when both lists have none. The stop always exists at finite rank
and is directly detectable without a self-pole bound or an all-pairs scan.
If total scan count is o(N sqrt N), the original radial Schur determinant
and the diagonal-pole-removed complex Jacobian have zero free-energy rate.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Filter Matrix Chamber Chamber.Homotopy Independent Baryonic
open AdS4CFT3.Twisted.RadialPinning AdS4CFT3.Twisted.MarkedNeighbors
open scoped Matrix Topology

def wallScan {N : ℕ} (p : Region) (w : Point N) (m : ℕ) : ℕ :=
  shortCount p w true (expCut m/cosFloor p) (expCut m)+
    shortCount p w false (expCut m/cosFloor p) (expCut m)

def scanTotal {N : ℕ} (p : Region) (w : Point N) (M : ℕ) : ℕ :=
  ∑ m∈range M,wallScan p w m

theorem scan_detects_risk {N k : ℕ} {p : Region} {w : Point N} {η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hk : 0<k) (S : State p (levelTime k hk) η w) (m : ℕ) :
    (dangerRows p w (expCut m)).card≤2*wallScan p w m :=
  (genuine_crowding_census ha hb hk S (expCut_le_one m)).2

theorem scan_stop_implies_clear {N k : ℕ} {p : Region} {w : Point N} {η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hk : 0<k) (S : State p (levelTime k hk) η w) {M : ℕ}
    (stop : wallScan p w M=0) (i : Fin N) : expCut M≤rowClear p w i := by
  have count := scan_detects_risk ha hb hk S M
  rw [stop,mul_zero] at count
  have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero count)
  by_contra! bad
  have mem : i∈dangerRows p w (expCut M) := mem_filter.mpr ⟨mem_univ _,bad⟩
  exact (notMem_empty i) (empty ▸ mem)

/-- Existence of a finite stopping depth. This proof uses a one-site
angular depth, but the scan can terminate much earlier by testing the
observable count itself. -/
theorem finite_scan_stop {N : ℕ} {p : Region} {w : Point N} {t η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (S : State p t η w) : ∃ M,wallScan p w M=0 := by
  let γ := cosFloor p
  have γp : 0<γ := floor_positive p ha hb
  let c := fun i=>γ*min (wallDepth p w true i) (wallDepth p w false i)
  have pos (i : Fin N) : 0<c i := mul_pos γp (lt_min (depth_pos S i true) (depth_pos S i false))
  let M := maxHeight c
  have all (i : Fin N) : expCut M≤c i := by
    apply le_of_not_gt
    intro low
    have high := (active_height (pos i) M).mpr low
    exact (not_lt.mpr (le_sup (f:=logHeight ∘ c) (mem_univ i))) high
  have empty (side : Bool) : wallSites p w side (expCut M/γ)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have q := (mem_filter.mp hi).2
    have e : expCut M/γ≤min (wallDepth p w true i) (wallDepth p w false i) :=
      (div_le_iff₀ γp).mpr (by simpa [c,mul_comm] using all i)
    cases side
    · exact (not_lt.mpr (e.trans (min_le_right ..))) q
    · exact (not_lt.mpr (e.trans (min_le_left ..))) q
  refine ⟨M,?_⟩
  change shortCount p w true (expCut M/γ) (expCut M)+shortCount p w false (expCut M/γ) (expCut M)=0
  simp [shortCount,empty,shortBonds]

theorem marked_log_upper {N k : ℕ} {p : Region} {w : Point N} {η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hk : 0<k) (S : State p (levelTime k hk) η w) {M : ℕ}
    (stop : wallScan p w M=0) :
    (∑ i,Real.log (1+(rowClear p w i)⁻¹)) ≤ 2*(scanTotal p w M:ℝ)+(N:ℝ)*Real.log 2 := by
  have upper := log_price_at_cutoff (rowClear p w) (rowClear_pos S) (rowClear_le_one p w) M
    (scan_stop_implies_clear ha hb hk S stop)
  have raw := sum_le_sum (s:=range M) (fun m _=>scan_detects_risk ha hb hk S m)
  rw [←mul_sum] at raw
  have asReal : ((∑ m∈range M,(dangerRows p w (expCut m)).card):ℕ) ≤ 2*(scanTotal p w M:ℝ) := by
    exact_mod_cast raw
  exact upper.trans (add_le_add asReal le_rfl)

theorem genuine_marked_scan_rates {k : ℕ} (hk : 0<k) {p : Region} {η : ℝ}
    (ha : 0<p.α) (hb : 0<p.β) (hη : Independent.allowed p η)
    (w : (N:ℕ)→Point N) (S : ∀ n,State p (levelTime k hk) η (w n))
    (M : ℕ→ℕ) (stopped : ∀ᶠ n : ℕ in atTop,wallScan p (w n) (M n)=0)
    (small : Tendsto (fun n : ℕ=>(scanTotal p (w n) (M n):ℝ)/sizeScale n) atTop (𝓝 0)) :
    (Tendsto (fun n => Real.log (radialSchur (k:ℝ) (fun i j=>coeff p (dif (w n) i j))).det/
      sizeScale n) atTop (𝓝 0)) ∧
    Tendsto (fun n => Real.log (poleRemovedJacobian (k:ℝ) (fun i j=>coeff p (dif (w n) i j)))/
      sizeScale n) atTop (𝓝 0) := by
  apply genuine_canonical_rates hk ha hb hη w S
  have van : Tendsto (fun n : ℕ=>(n:ℝ)*Real.log 2/sizeScale n) atTop (𝓝 0) := by
    simpa [mul_comm (Real.log 2)] using nlog_cost (Real.log 2) 0
  have both : Tendsto (fun n : ℕ=>(2*(scanTotal p (w n) (M n):ℝ)+(n:ℝ)*Real.log 2)/sizeScale n)
      atTop (𝓝 0) := by simpa [add_div,mul_div_assoc] using (small.const_mul 2).add van
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds both
  · filter_upwards [eventually_gt_atTop 0] with n hn
    apply div_nonneg _ (scale_pos hn).le
    apply sum_nonneg
    intro i _
    exact Real.log_nonneg (by linarith [inv_nonneg.mpr (rowClear_pos (S n) i).le])
  · filter_upwards [stopped,eventually_gt_atTop 0] with n cut hn
    exact div_le_div_of_nonneg_right (marked_log_upper ha hb hk (S n) cut) (scale_pos hn).le

#print axioms finite_scan_stop
#print axioms genuine_marked_scan_rates
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

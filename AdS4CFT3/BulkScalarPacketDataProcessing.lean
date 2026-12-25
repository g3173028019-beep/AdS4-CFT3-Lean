import AdS4CFT3.BulkScalarPacketAbsolute
import AdS4CFT3.BulkScalarPacketNestingKernel
import AdS4CFT3.BulkScalarCoherentFisher

/-!
# Data processing for arbitrary nested off-center disks at m²≥0

This is a bulk proof of monotonicity, not a postulated quantum
data-processing inequality. The canonical stress is nonnegative in
this mass range, while the exact two-circle identity compares modular
lapses even when the disks are internally tangent. There are no
homogeneity, compact-support, or radial-wave assumptions.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.ScalarPacket
open BulkBallGravity

theorem wedge_lapse_iff (a b : ℝ) {R : ℝ} (rp : 0<R) (p : Point) :
    p∈openWedge a b R ↔ 0<p.2 ∧ 0<ballLapse a b R p := by
  constructor
  · rintro ⟨z,h⟩
    exact ⟨z,div_pos (sub_pos.mpr ((Real.lt_sqrt z.le).mp h)) rp⟩
  · rintro ⟨z,h⟩; exact ⟨z,(Real.lt_sqrt z.le).mpr (sub_pos.mp ((div_pos_iff_of_pos_right rp).mp h))⟩

theorem nesting_domain (a b A B : ℝ) {r R : ℝ} (rp : 0<r) (inc : includes a b r A B R) :
    openWedge a b r⊆openWedge A B R := by
  intro p hp
  obtain ⟨z,K⟩:=(wedge_lapse_iff a b rp p).mp hp
  exact (wedge_lapse_iff A B (rp.trans_le inc.1) p).mpr ⟨z,K.trans_le (lapse_isotone a b A B rp inc p)⟩

def localBoostSource (U : CauchyData) (L d : ℝ) (p : Point) :=
  π*L^2/(2*p.2^2)*((depthSlope U d p.1 p.2)^2+
  d*(d-3)*(field U d p.1 p.2)^2/p.2^2+(p.2^d)^2*horizontalTerms U p)

theorem exact_lapse_source (U : CauchyData) {L R : ℝ} (lp : 0<L) (rp : 0<R) (d a b : ℝ)
    {p : Point} (hp : p∈openWedge a b R) :
    actualCurrent U L R d a b p.1 p.2=ballLapse a b R p*localBoostSource U L d p := by
  have pos:=sqrt_pos.mp (hp.1.trans hp.2)
  rw [true_stress U lp rp hp.1 d a b p.1 pos.le]
  unfold rawDensity massEnergy ballLapse localBoostSource capHeight; rw [sq_sqrt pos.le]
  field_simp [rp.ne',hp.1.ne'] <;> ring

theorem positive_boost_source (U : CauchyData) {d : ℝ} (mass : 3≤d) (L : ℝ) (p : Point) :
    0≤localBoostSource U L d p := by
  have A:=sub_nonneg.mpr mass
  have B : 0≤d := by linarith only [mass]
  unfold localBoostSource horizontalTerms; positivity

theorem nested_disk_energy (U : CauchyData) {d L r R : ℝ} (mass : 3≤d) (lp : 0<L) (rp : 0<r)
    (a b A B : ℝ) (inc : includes a b r A B R) :
    squareEnergy U L r d a b≤squareEnergy U L R d A B := by
  let f:=fun a b r (p:Point)=>actualCurrent U L r d a b p.1 p.2
  have D : 3/2<d := by linarith only [mass]
  have Rp:=rp.trans_le inc.1
  have intens (a b : ℝ) {r:ℝ} (r0:0<r) :
      squareEnergy U L r d a b=∫p in openWedge a b r,f a b r p :=
    (true_matter_energy U L d a b lp r0 D).symm.trans (chart_setIntegral a b r (f a b r))
  rw [intens a b rp,intens A B Rp]
  have sub:=nesting_domain a b A B rp inc
  have I:=above_absolute U L d A B lp Rp D
  have T : ∀p∈openWedge a b r,f a b r p≤f A B R p := by
    intro p h; unfold f; rw [exact_lapse_source U lp rp d a b h,exact_lapse_source U lp Rp d A B (sub h)]
    exact mul_le_mul_of_nonneg_right (lapse_isotone a b A B rp inc p) (positive_boost_source U mass L p)
  have N : 0≤ᵐ[volume.restrict (openWedge A B R)] f A B R := by
    filter_upwards [ae_restrict_mem (wedge_open A B R).measurableSet] with p hp
    change 0≤actualCurrent U L R d A B p.1 p.2
    rw [exact_lapse_source U lp Rp d A B hp]
    exact mul_nonneg ((wedge_lapse_iff A B Rp p).mp hp).2.le (positive_boost_source U mass L p)
  calc (∫p in openWedge a b r,f a b r p)≤∫p in openWedge a b r,f A B R p :=
        setIntegral_mono_on (above_absolute U L d a b lp rp D) (I.mono_set sub) (wedge_open a b r).measurableSet T
       _≤_ := setIntegral_mono_set I N (ae_of_all _ (fun _ h=>sub h))

theorem nested_coherent_relative {U : CauchyData} {d L r R a b A B E1 E2 : ℝ}
    (F1 : WeylCuts U L r d a b) (F2 : WeylCuts U L R d A B)
    (mass : 3≤d) (lp : 0<L) (rp : 0<r) (inc : includes a b r A B R)
    (S1 : Tendsto F1.relative (𝓝[>] 0) (𝓝 E1)) (S2 : Tendsto F2.relative (𝓝[>] 0) (𝓝 E2)) :
    E1≤E2 := by
  have D : 3/2≤d := by linarith only [mass]
  rw [tendsto_nhds_unique S1 (true_relative_limit F1 lp rp D),
      tendsto_nhds_unique S2 (true_relative_limit F2 lp (rp.trans_le inc.1) D)]
  exact nested_disk_energy U mass lp rp a b A B inc

#print axioms nested_disk_energy
#print axioms nested_coherent_relative
end AdS4CFT3.ScalarPacket

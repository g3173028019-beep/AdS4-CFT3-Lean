import AdS4CFT3.DiskBlackBraneShotDictionary
import AdS4CFT3.DiskBlackBraneShootingRange

/-!
# Restoring an anchored regular polar profile from a tip-normalized shot

At t=0, the completed running mass equals the selected physical mass.
The logarithmic radius is therefore anchored by construction. Positivity
of the running mass follows from monotonicity and the strictly positive
tip load; no logarithm of zero or ad hoc boundary regularity is used.
-/
noncomputable section
open Real Set Metric Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def completedMass (q x : ℝ) := if x=1 then boundaryMass q else orbitMass q x
def shotHeight (q t : ℝ) := log (completedMass q (1-t)/boundaryMass q)/3
def rayState (q t : ℝ) := capOrbit q (1-t)
def shotSlope (q t : ℝ) := axisVelocity t (rayState q t).1 (-(rayState q t).2)

theorem reverse_mem {t : ℝ} (h : t∈Ioc (0:ℝ) 1) : 1-t∈Ico (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr h.2,by linarith [h.1]⟩

theorem completedMass_cont {q : ℝ} (hq : q∈Ico (0:ℝ) 1) : ContinuousOn (completedMass q) (Icc 0 1) := by
  have hh : q∈Icc (0:ℝ) q := ⟨hq.1,le_rfl⟩
  obtain ⟨f,L,E⟩ := (orbit_mass_lip hh hq.2).extend_real
  have h : Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (boundaryMass q)) := by
    apply (orbit_mass_completion hh hq.2).1.congr'
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with x hx
    exact E (show x∈Ico (0:ℝ) 1 from ⟨hx.1.le,hx.2⟩)
  have e : f 1=boundaryMass q := tendsto_nhds_unique (L.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h
  apply L.continuous.continuousOn.congr
  intro x hx
  rcases lt_or_eq_of_le hx.2 with lt|r
  · simpa only [completedMass,if_neg lt.ne] using E (show x∈Ico (0:ℝ) 1 from ⟨hx.1,lt⟩)
  · subst x; simp [completedMass,e]

theorem completedMass_pos {q x : ℝ} (hq : q∈Ioo (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) : 0<completedMass q x := by
  rcases lt_or_eq_of_le hx.2 with lt|r
  · rw [completedMass,if_neg lt.ne]
    have H := (orbit_increments (q:=q) (Q:=q) ⟨hq.1.le,le_rfl⟩ hq.2 (x:=0) ⟨le_rfl,zero_lt_one⟩ ⟨hx.1,lt⟩ hx.1).1
    have V : orbitMass q 0=q := by simp [orbitMass,runningMass,orbit_tip ⟨hq.1.le,hq.2.le⟩]
    rw [V] at H; linarith [hq.1]
  · subst x; simpa only [completedMass,if_true] using hq.1.trans_le (boundaryMass_ge_tip (show q∈Ico (0:ℝ) 1 from ⟨hq.1.le,hq.2⟩))

theorem shotHeight_cont {q : ℝ} (h : q∈Ioo (0:ℝ) 1) : ContinuousOn (shotHeight q) (Icc 0 1) := by
  have m0 := h.1.trans_le (boundaryMass_ge_tip (show q∈Ico (0:ℝ) 1 from ⟨h.1.le,h.2⟩))
  have rev (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 1-t∈Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,by linarith [ht.1]⟩
  have cm : ContinuousOn (fun t=>completedMass q (1-t)) (Icc (0:ℝ) 1) :=
    (completedMass_cont (show q∈Ico (0:ℝ) 1 from ⟨h.1.le,h.2⟩)).comp (continuousOn_const.sub continuousOn_id) rev
  exact ((cm.div_const _).log (fun t ht=>(div_pos (completedMass_pos h (rev t ht)) m0).ne')).div_const _

theorem shot_anchor {q : ℝ} (h : q∈Ioo (0:ℝ) 1) : shotHeight q 0=0 := by
  have p := h.1.trans_le (boundaryMass_ge_tip (show q∈Ico (0:ℝ) 1 from ⟨h.1.le,h.2⟩))
  simp [shotHeight,completedMass,p.ne']

theorem orbit_load {q t : ℝ} (hq : q∈Ioo (0:ℝ) 1) (ht : t∈Ioc (0:ℝ) 1) :
    load (boundaryMass q) t (shotHeight q t)=(rayState q t).1 := by
  have hx := reverse_mem ht
  have mp := hq.1.trans_le (boundaryMass_ge_tip (show q∈Ico (0:ℝ) 1 from ⟨hq.1.le,hq.2⟩))
  have M := completedMass_pos hq (Ico_subset_Icc_self hx)
  unfold load shotHeight
  rw [show 3*(log (completedMass q (1-t)/boundaryMass q)/3)=log (completedMass q (1-t)/boundaryMass q) by ring,
    Real.exp_log (div_pos M mp)]
  rw [completedMass,if_neg hx.2.ne,orbitMass,runningMass,sub_sub_cancel]
  unfold rayState
  field_simp [mp.ne',ht.1.ne']

theorem ray_square {q t : ℝ} (hq : q∈Ico (0:ℝ) 1) (ht : t∈Ioc (0:ℝ) 1) :
    (rayState q t).1∈Ico (0:ℝ) 1 ∧ t^2*(rayState q t).2∈Icc (0:ℝ) 1 := by
  have E := orbit_square ⟨hq.1,hq.2.le⟩ (reverse_mem ht)
  refine ⟨⟨E.1,E.2.1.trans_lt hq.2⟩,?_⟩
  simpa only [shotTilt,sub_sub_cancel,rayState] using E.2.2

theorem shotSlope_cont {q : ℝ} (hq : q∈Ico (0:ℝ) 1) : ContinuousOn (shotSlope q) (Ioc 0 1) := by
  let A := rayState q
  have c : ContinuousOn A (Ioc (0:ℝ) 1) :=
    (orbit_continuous_half ⟨hq.1,hq.2.le⟩).comp (continuousOn_const.sub continuousOn_id) (fun _=>reverse_mem)
  have gap (t : ℝ) (ht : t∈Ioc (0:ℝ) 1) : 0<axisGap t (A t).1 (-(A t).2) := by
    obtain ⟨K,J⟩ := ray_square hq ht
    rw [square_axis_gap]
    exact (sq_pos_of_pos ht.1).trans_le (square_gap_bounds (Ioc_subset_Icc_self ht) ⟨K.1,K.2.le⟩ J).1
  have taper0 (t : ℝ) (ht : t∈Ioc (0:ℝ) 1) : 0<taper t (A t).1 := by
    obtain ⟨K,J⟩ := ray_square hq ht
    have g := square_gap_bounds (Ioc_subset_Icc_self ht) ⟨K.1,K.2.le⟩ J
    exact (sq_pos_of_pos ht.1).trans_le (g.1.trans g.2.1)
  have angC : ContinuousOn ang (Ioc (0:ℝ) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have tpC : ContinuousOn (fun t=>taper t (A t).1) (Ioc (0:ℝ) 1) := continuousOn_const.sub (angC.mul c.fst)
  have gC : ContinuousOn (fun t=>axisGap t (A t).1 (-(A t).2)) (Ioc (0:ℝ) 1) :=
    tpC.sub (((continuousOn_const.sub c.fst).mul angC).mul (((continuousOn_id.pow 2).mul c.snd.neg).pow 2))
  have nC : ContinuousOn (fun t=>axisNorm t (A t).1 (-(A t).2)) (Ioc (0:ℝ) 1) :=
    continuous_sqrt.comp_continuousOn (continuousOn_const.div gC (fun t ht=>(gap t ht).ne'))
  exact (((((continuousOn_const.sub c.fst).mul (continuousOn_id.pow 2)).mul c.snd.neg).mul nC).sub (continuousOn_id.mul c.fst)).div
    tpC (fun t ht=>(taper0 t ht).ne')

#print axioms orbit_load
#print axioms shotSlope_cont
end AdS4CFT3.DiskThermal.BlackBrane

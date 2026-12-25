import AdS4CFT3.DiskBlackBraneShiftSupport
import AdS4CFT3.DiskBlackBraneTipOrder

/-!
# Strong comparison for concentric disks at finite temperature

The same neutral black-brane metric admits two disks with different anchoring
radii. In a common radial chart their logarithmic heights differ by a
constant translation of one normalized profile. The product of this gap and
the renormalized flux gap has a strictly positive derivative whenever the
heights differ; it ends at zero at the polar axis. A putative contact
before the axis would force coincidence all the way to the two distinct
tips. This proves strict separation, without assuming a comparison
principle for a singular two-point boundary-value problem.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def heightGap (d : ℝ) (u v : ℝ→ℝ) (t : ℝ) := v t+d-u t

def fluxGap (m n : ℝ) (u p v r : ℝ→ℝ) (t : ℝ) :=
  completeFlux n v r t-completeFlux m u p t

def crossingPair (m n d : ℝ) (u p v r : ℝ→ℝ) (t : ℝ) :=
  heightGap d u v t*fluxGap m n u p v r t

def crossingDensity (m n d : ℝ) (u p v r : ℝ→ℝ) (t : ℝ) :=
  (v t+d-u t)*(force t (load n t (v t)) (r t)-force t (load m t (u t)) (p t))+
    (r t-p t)*(momentum t (load n t (v t)) (r t)-momentum t (load m t (u t)) (p t))

theorem crossing_deriv {m n d t : ℝ} {u p v r : ℝ→ℝ} (S : Extremal m u p)
    (T : Extremal n v r) (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (crossingPair m n d u p v r) (crossingDensity m n d u p v r t) t := by
  have h := (((T.tangent t ht).add_const d).fun_sub (S.tangent t ht)).fun_mul
    ((completeFlux_d T ht).fun_sub (completeFlux_d S ht))
  apply h.congr_deriv
  unfold crossingDensity completeFlux radialFlux
  simp only [if_neg ht.1.ne']; ring

theorem crossing_positive {m n d t : ℝ} {u p v r : ℝ→ℝ} (S : Extremal m u p)
    (T : Extremal n v r) (hm : 0<m) (hn : n=m*exp (3*d)) (ht : t∈Ioo (0:ℝ) 1)
    (h : u t≠v t+d ∨ p t≠r t) : 0<crossingDensity m n d u p v r t := by
  have N := extremal_in_sector T (hn ▸ (mul_pos hm (exp_pos _)).le) ht
  have e : load m t (v t+d)=load n t (v t) := by rw [translated_load,←hn]
  have Z : DiskSector m t (v t+d) (r t) := ⟨by rw [e]; exact N.exterior,N.incline,by rw [e]; exact N.decay⟩
  have J := sector_gradient_strict (extremal_in_sector S hm.le ht) Z hm ht h
  rw [e] at J; exact J

theorem crossing_monotone {m n d : ℝ} {u p v r : ℝ→ℝ} (S : Extremal m u p)
    (T : Extremal n v r) (hm : 0<m) (hn : n=m*exp (3*d)) :
    MonotoneOn (crossingPair m n d u p v r) (Icc 0 1) := by
  have np : 0<n := hn ▸ mul_pos hm (exp_pos _)
  have C : ContinuousOn (crossingPair m n d u p v r) (Icc 0 1) :=
    (((T.continuous.add continuousOn_const).sub S.continuous).mul
      ((completeFlux_cont T np.le).sub (completeFlux_cont S hm.le)))
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) C
  · intro x h; rw [interior_Icc] at h
    exact (crossing_deriv S T h).differentiableAt.differentiableWithinAt
  · intro x h; rw [interior_Icc] at h
    rw [(crossing_deriv S T h).deriv]
    by_cases wc : u x=v x+d ∧ p x=r x
    · simp [crossingDensity,wc.1,wc.2]
    · exact (crossing_positive S T hm hn h (by tauto)).le

theorem crossing_axis (m n d : ℝ) (u p v r : ℝ→ℝ) : crossingPair m n d u p v r 1=0 := by
  simp [crossingPair,fluxGap,completeFlux,radialFlux,axis_momentum]

/-- The endpoint product is strictly negative even at the UV boundary,
using the completed (not the pointwise coordinate-singular) momentum. -/
theorem crossing_strict_negative {m n d t : ℝ} {u p v r : ℝ→ℝ} (S : Extremal m u p)
    (T : Extremal n v r) (hm : 0<m) (hn : n=m*exp (3*d))
    (tip : u 1≠v 1+d) (ht : t∈Ico (0:ℝ) 1) : crossingPair m n d u p v r t<0 := by
  let W := crossingPair m n d u p v r
  have M := crossing_monotone S T hm hn
  have h1 : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have cap : W 1=0 := crossing_axis _ _ _ _ _ _ _
  have nonpos {y : ℝ} (hy : y∈Icc (0:ℝ) 1) : W y≤0 := (M hy h1 hy.2).trans_eq cap
  apply lt_of_le_of_ne (nonpos (Ico_subset_Icc_self ht))
  intro zero
  have flat {y : ℝ} (hy : y∈Icc t 1) : W y=0 :=
    le_antisymm (nonpos ⟨ht.1.trans hy.1,hy.2⟩) (zero ▸ M (Ico_subset_Icc_self ht) ⟨ht.1.trans hy.1,hy.2⟩ hy.1)
  have eq : EqOn u (fun y=>v y+d) (Ioo t 1) := by
    intro y hy
    by_contra neq
    have D := crossing_deriv (d:=d) S T (show y∈Ioo (0:ℝ) 1 from ⟨ht.1.trans_lt hy.1,hy.2⟩)
    have A : HasDerivAt W 0 y := (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with x hx; exact flat (Ioo_subset_Icc_self hx))
    exact (crossing_positive S T hm hn ⟨ht.1.trans_lt hy.1,hy.2⟩ (Or.inl neq)).ne (A.unique D)
  have sub : Icc t 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left ht.1
  have closure : Icc t 1 ⊆ closure (Ioo t 1) := by rw [closure_Ioo ht.2.ne]
  have atAxis := eq.of_subset_closure (S.continuous.mono sub)
    ((T.continuous.add continuousOn_const).mono sub) Ioo_subset_Icc_self closure
  exact tip (atAxis (show (1:ℝ)∈Icc t 1 from ⟨ht.2.le,le_rfl⟩))

theorem crossing_separation {m n d : ℝ} {u p v r : ℝ→ℝ} (S : Extremal m u p)
    (T : Extremal n v r) (hm : 0<m) (hn : n=m*exp (3*d)) (tip : u 1<v 1+d) :
    (∀ t∈Icc (0:ℝ) 1, u t<v t+d) ∧ (∀ t∈Ico (0:ℝ) 1, completeFlux n v r t<completeFlux m u p t) := by
  have C : ContinuousOn (heightGap d u v) (Icc 0 1) := (T.continuous.add continuousOn_const).sub S.continuous
  have gap {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : 0<heightGap d u v t := by
    by_contra nh
    have h0 := le_of_not_gt nh
    have tipG : 0<heightGap d u v 1 := sub_pos.mpr tip
    obtain ⟨y,hy,zero⟩ := intermediate_value_Icc ht.2 (C.mono (Icc_subset_Icc_left ht.1))
      (show (0:ℝ)∈Icc (heightGap d u v t) (heightGap d u v 1) from ⟨h0,tipG.le⟩)
    have y1 : y<1 := lt_of_le_of_ne hy.2 (fun e=>by subst y; exact tipG.ne' zero)
    have J := crossing_strict_negative S T hm hn tip.ne ⟨ht.1.trans hy.1,y1⟩
    simp [crossingPair,zero] at J
  refine ⟨fun t ht=>sub_pos.mp (gap ht),?_⟩
  intro t ht
  have N := crossing_strict_negative S T hm hn tip.ne ht
  have G := gap (Ico_subset_Icc_self ht)
  exact sub_neg.mp (neg_of_mul_neg_right N G.le)

/-- Nonperturbative ordering of normalized profiles after restoring the
relative physical radius. This applies at every polar angle including
both conformal boundary and turning axis. -/
theorem physical_disk_order {m n d : ℝ} (hm : 0<m) (mn : m<n) (hn : n=m*exp (3*d)) :
    (∀ t∈Icc (0:ℝ) 1, (physicalDisk m).1 t<(physicalDisk n).1 t+d) ∧
    (∀ t∈Ico (0:ℝ) 1, completeFlux n (physicalDisk n).1 (physicalDisk n).2 t<
      completeFlux m (physicalDisk m).1 (physicalDisk m).2 t) := by
  have np := hm.trans mn
  have tip := physicalTip_strictMono (show m∈Ici (0:ℝ) from hm.le) (show n∈Ici (0:ℝ) from np.le) mn
  change load m 1 ((physicalDisk m).1 1)<load n 1 ((physicalDisk n).1 1) at tip
  have e := translated_load m d 1 ((physicalDisk n).1 1)
  rw [←hn] at e; rw [←e] at tip
  simp only [load,one_pow,mul_one] at tip
  have N := exp_lt_exp.mp ((mul_lt_mul_iff_right₀ hm).mp tip)
  apply crossing_separation (physical_disk_regular hm.le) (physical_disk_regular np.le) hm hn
  linarith

#print axioms physical_disk_order
end AdS4CFT3.DiskThermal.BlackBrane
